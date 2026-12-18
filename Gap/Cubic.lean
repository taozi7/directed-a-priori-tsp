import Gap.Far
import Gap.Heavy
import Gap.Depot
import Gap.Peel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# An unconditional cubic bound

The light-customer lemma is used with an adaptive *construction* parameter
s, chosen before any service is realized. The deterministic budget r decreases
by 1/6400 per call. If M is in ((r-1/6400)^2,r^2], s=1/r pays constant cost
and removes enough mass for the next budget. The completed tour is fixed.
-/
noncomputable section
namespace Gap.Cubic
open Gap.Model Gap.Windows
variable {V : Type} [DecidableEq V]

private theorem tail_size {n K s : ℝ} (hn : 0 ≤ n) (hk : 400 ≤ K)
    (size : n ≤ K^4) (small : K * s^2 ≤ 1) :
    2 * (n^3 * s^50) ≤ 1/4 := by
  have hk0 : 0 ≤ K := by linarith
  have h1 : 8 * n^3 ≤ K^25 := by
    calc
      8*n^3 ≤ K * (K^4)^3 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ hn size 3) (by positivity) hk0
      _ = K^13 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have h2 := pow_le_pow_left₀ (mul_nonneg hk0 (sq_nonneg s)) small 25
  rw [mul_pow, ← pow_mul, one_pow] at h2
  have h := (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ s^50)).trans h2
  linarith

private theorem decrease {M K r : ℝ} (large : K < M) (hk : 400 ≤ K)
    (pos : 0 ≤ r) (before : M ≤ r^2) (need : (r-1/6400)^2 < M) :
    0 < r ∧ K * (1/r)^2 ≤ 1 ∧ M * (1/r)^2 ≤ 1 ∧
    ∀ t : ℝ, M * (1/r) ≤ 800*t → M - t ≤ (r-1/6400)^2 := by
  have h : 1 ≤ r := by
    by_contra! x
    nlinarith only [x,pos,large,hk,before]
  have hr : 0 < r := by linarith
  have hm : M * (1/r)^2 ≤ 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr before
  refine ⟨hr, (mul_le_mul_of_nonneg_right large.le (sq_nonneg _)).trans hm, hm, ?_⟩
  intro t step
  have hq : r^2 ≤ 4*M := by
    have h1 := pow_le_pow_left₀ pos (show r ≤ 2*(r-1/6400) by linarith) 2
    linarith
  have hsmall : r/3200 ≤ t := by
    apply le_of_mul_le_mul_right _ hr
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hr] at step
    linarith
  linarith only [before, hsmall]

/-- A finite induction, not an asymptotic recurrence. No additional
regularity of the instance or oracle for serving light customers is assumed. -/
theorem thin (I : Instance V) (o : V) (ho : o ∈ I.vertices) (hp : I.p o = 1)
    (hb : B I ≤ 1) {K : ℝ} (hk : 400 ≤ K) (size : I.vertices.length ≤ K^4)
    (q : ℕ) (cap : (q:ℝ)/6400 ≤ K) (S : List V)
    (nd : S.Nodup) (sub : S ⊆ I.vertices) (miss : o ∉ S)
    (rad : ∀ v ∈ S, Far.radius I o v ≤ 4)
    (diam : ∀ v ∈ S, ∀ u ∈ S, I.D.d v u ≤ 8)
    (low : ∀ v ∈ S, I.p v ≤ 1/K)
    (bound : mass I.p S ≤ ((q:ℝ)/6400)^2) :
    ∃ l, l.Perm S ∧ depotCost I o l ≤ 24*q + 4*K := by
  induction q generalizing S with
  | zero =>
    refine ⟨S, .refl _, (singleton_bound I o S sub rad).trans ?_⟩
    simp only [Nat.cast_zero, zero_div, zero_pow (by decide : (2:ℕ) ≠ 0)] at bound ⊢
    linarith
  | succ q ih =>
    by_cases stop : mass I.p S ≤ K
    · exact ⟨S, .refl _, (singleton_bound I o S sub rad).trans
        (by linarith [Nat.cast_nonneg (α:=ℝ) (q+1)])⟩
    let r : ℝ := ((q+1:ℕ):ℝ) / 6400
    have re : ((q:ℝ)/6400) = r-1/6400 := by unfold r; rw [Nat.cast_succ]; ring
    have cq : (q:ℝ)/6400 ≤ K := by change r ≤ K at cap; linarith only [re,cap]
    by_cases ready : mass I.p S ≤ ((q:ℝ)/6400)^2
    · obtain ⟨l, hl, he⟩ := ih cq S nd sub miss rad diam low ready
      exact ⟨l,hl,by rw [Nat.cast_succ]; linarith⟩
    rw [re] at ready
    obtain ⟨hr,hs,hcost,step⟩ := decrease (not_le.mp stop) hk
      (by unfold r; positivity : 0 ≤ r) bound (not_le.mp ready)
    have small : ∀ v ∈ S, I.p v ≤ 1/r :=
      fun v hv => (low v hv).trans (one_div_le_one_div_of_le hr cap)
    have hsiz : (S.length:ℝ) ≤ K^4 := (Nat.cast_le.mpr (nd.subperm sub).length_le).trans size
    obtain ⟨batch, hn, hi, prog, price⟩ :=
      normalized_light_step I o nd sub ho miss hp hb
        (by positivity : 0 ≤ 1/r) small diam
        (hk.trans (not_le.mp stop).le) rfl (tail_size (Nat.cast_nonneg _) hk hsiz hs)
    obtain ⟨rest, sr, perm, eq⟩ := peel I.p nd hn hi
    have rem : mass I.p rest ≤ ((q:ℝ)/6400)^2 := by
      rw [re]
      linarith only [step _ prog,eq]
    obtain ⟨l,hl,he⟩ := ih cq rest (nd.sublist sr) (sr.subset.trans sub)
      (fun h => miss (sr.subset h)) (fun v h => rad v (sr.subset h))
      (fun v h u hu => diam v (sr.subset h) u (sr.subset hu))
      (fun v h => low v (sr.subset h)) rem
    refine ⟨batch ++ l, (hl.append_left _).trans perm, (batches I o _ _).trans ?_⟩
    rw [Nat.cast_succ]
    linarith only [he,price,hcost]

/-- Separate far, high-probability and light customers, and shortcut
the resulting lists in a single order. -/
theorem normalized (I : Instance V) (o : V) (ho : o ∈ I.vertices) (hp : I.p o = 1)
    (hb : B I ≤ 1) {K : ℕ} (hk : 400 ≤ K) (size : I.vertices.length ≤ K^3) :
    P I ≤ 153606 * K := by
  obtain ⟨F,R,hperm,_,rad,diam,_,hc⟩ := Far.removal I o ho hp hb
  have ndall := hperm.nodup_iff.mpr I.nodup
  have nd : R.Nodup := (List.nodup_append.mp (List.nodup_cons.mp ndall).2).2.1
  have sub : R ⊆ I.vertices := fun _ h =>
    hperm.mem_iff.mp (List.mem_cons_of_mem o (List.mem_append_right F h))
  have miss : o ∉ R := fun h => (List.nodup_cons.mp ndall).1 (List.mem_append_right F h)
  let p : V → Bool := fun v => decide (1/(K:ℝ) ≤ I.p v)
  let H := R.filter p
  let S := R.filter (fun v => !p v)
  have sh : H ⊆ R := List.filter_sublist.subset
  have ss : S ⊆ R := List.filter_sublist.subset
  obtain ⟨heavy, hh, ph⟩ := Heavy.heavy I o ho hp H (nd.filter p) (sh.trans sub)
    (fun h => miss (sh h)) (by omega : 1 ≤ K)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have hl : ∀ v ∈ S, I.p v ≤ 1/(K:ℝ) := by
    intro v hv
    have hn : ¬ 1/(K:ℝ) ≤ I.p v := by simpa [p] using (List.mem_filter.mp hv).2
    exact (not_le.mp hn).le
  have hk' : (400:ℝ) ≤ K := by exact_mod_cast hk
  have size' : (I.vertices.length:ℝ) ≤ (K:ℝ)^3 := by exact_mod_cast size
  have nds : S.Nodup := nd.filter _
  have q : ((↑(6400*K) : ℝ) / 6400) = K := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; ring
  have bound : mass I.p S ≤ (K:ℝ)^2 := by
    refine (mass_cap hl).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by linarith : (0:ℝ) < K)]
    rw [← pow_succ]
    exact (Nat.cast_le.mpr (nds.subperm (ss.trans sub)).length_le).trans size'
  obtain ⟨l, pl, cl⟩ := thin I o ho hp hb hk' (size'.trans (pow_le_pow_right₀ (by linarith) (by decide))) (6400*K) q.le S nds (ss.trans sub)
    (fun h => miss (ss h)) (fun v h => rad v (ss h))
    (fun v h u hu => diam v (List.mem_cons_of_mem o (ss h)) u (List.mem_cons_of_mem o (ss hu)))
    hl (by rw [q]; exact bound)
  have perm : (heavy ++ l).Perm R := (hh.append pl).trans (List.filter_append_perm p R)
  have hi := (hc _ perm).trans (add_le_add_left (batches I o heavy l) _)
  rw [Nat.cast_mul, Nat.cast_ofNat] at cl
  linarith only [hi, ph, cl, hk', mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) K)]

theorem transfer (I : Instance V) {C : ℝ} (hC : 1 ≤ C)
    (bound : ∀ J : Instance V, J.vertices = I.vertices → B J = 1 →
      ∀ o ∈ J.vertices, J.p o = 1 → P J ≤ C) :
    P I ≤ (6*C) * B I := by
  rcases Depot.reduction I with low | ⟨o,ho,_,hp,hq,hb⟩
  · exact (low _ (best_perm _ _)).trans (mul_le_mul_of_nonneg_right (by linarith) (B_nonneg I))
  let F := Depot.force I o
  rcases (B_nonneg F).eq_or_lt with h | pos
  · have z : P F ≤ 0 := by simpa [← h] using (sandwich F).2.2
    refine hq.trans (z.trans ?_)
    exact mul_nonneg (by linarith) (B_nonneg I)
  let J := rescale F (1/B F) (by positivity)
  have he : B J = 1 := (B_scale _ _).trans (one_div_mul_cancel pos.ne')
  have hj := bound J rfl he o ho hp
  change P (rescale F (1/B F) _) ≤ C at hj
  rw [P_scale, one_div, ← div_eq_inv_mul, div_le_iff₀ pos] at hj
  refine hq.trans (hj.trans ?_)
  have hh : B F ≤ 6 * B I := hb
  exact (mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ C)).trans_eq (by ring)

/-- Uniform finite form. No input certificate is required. -/
theorem cubic_parameter (I : Instance V) {K : ℕ} (hk : 400 ≤ K)
    (size : I.vertices.length ≤ K^3) : P I ≤ 921636 * K * B I := by
  have hk' : (400:ℝ) ≤ K := by exact_mod_cast hk
  rw [show (921636:ℝ)*K = 6*(153606*K) by ring]
  exact transfer I (by linarith) (fun J e b o ho hp =>
    normalized J o ho hp b.le hk (by rwa [e]))

/-- Cube-root scale, using a minimal integral cube root and cubing
both sides. Holds also when B is zero. -/
theorem cubic (I : Instance V) (hn : 400^3 ≤ I.vertices.length) :
    P I ^ 3 ≤ (2 * 921636 : ℝ)^3 * I.vertices.length * B I ^ 3 := by
  let n := I.vertices.length
  have ne : 1 ≤ n := by unfold n; omega
  have e : ∃ k : ℕ, n ≤ k^3 :=
    ⟨n, by simpa only [pow_one] using Nat.pow_le_pow_right ne (by decide : (1:ℕ) ≤ 3)⟩
  let k := Nat.find e
  have le : n ≤ k^3 := Nat.find_spec e
  have hk : 400 ≤ k := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (show k ≤ 399 by omega) 3
    change k^3 ≤ 63521199 at h'
    unfold n at le
    omega
  have pre : (k-1)^3 < n :=
    lt_of_not_ge (fun h => (Nat.not_le_of_lt (show k-1 < k by omega)) (Nat.find_min' e h))
  have hscale : k^3 ≤ 2^3*n := by
    exact (Nat.pow_le_pow_left (show k ≤ 2*(k-1) by omega) 3).trans
      ((Nat.mul_pow ..).le.trans (Nat.mul_le_mul_left _ pre.le))
  have hreal : (k:ℝ)^3 ≤ 2^3*(n:ℝ) := by exact_mod_cast hscale
  have h0 := (sandwich I).1.trans (sandwich I).2.1
  have hB := B_nonneg I
  refine (pow_le_pow_left₀ h0 (cubic_parameter I hk le) 3).trans ?_
  calc
    _ = ((921636:ℝ)^3 * B I ^ 3) * (k:ℝ)^3 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hreal
      (by positivity : 0 ≤ (921636:ℝ)^3 * B I ^ 3)).trans_eq (by unfold n; ring)

end Gap.Cubic
