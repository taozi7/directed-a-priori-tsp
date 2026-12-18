import Gap.WindowProduct

/-!
# Iteration and completion of the light remainder

The finite bound uses explicit dyadic parameters. No fresh randomness is
introduced during service. At each iteration the existential reference-sample
argument gives a fixed order for a subset, disjoint from the following orders.
-/
noncomputable section
namespace Gap.Model
open Gap.Windows
variable {V : Type} [DecidableEq V]

/-- Delete a batch, preserving all unserved customers exactly once. -/
private theorem residual (S l : List V) (hd : S.Nodup) (hl : l.Nodup) (h : l ⊆ S) :
    ∃ rest : List V, rest.Sublist S ∧ (l ++ rest).Perm S := by
  let r := S.filter (fun v => decide (v ∉ l))
  have hr : r.Sublist S := List.filter_sublist
  have hdis : l.Disjoint r := by
    apply List.disjoint_left.mpr
    intro v hv hv'
    exact (of_decide_eq_true (List.mem_filter.mp hv').2 : v ∉ l) hv
  have hn := List.nodup_append.mpr ⟨hl,hd.sublist hr,hdis⟩
  refine ⟨r,hr,(List.perm_ext_iff_of_nodup hn hd).mpr ?_⟩
  intro v
  by_cases hv : v ∈ l
  · simp [hv, h hv]
  · simp [r, hv]

omit [DecidableEq V] in
private theorem mass_perm (p : V → ℝ) {xs ys : List V} (h : xs.Perm ys) :
    mass p xs = mass p ys := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [mass, mass, ih]
  | swap x y xs => simp only [mass]; rw [add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Stop at mass T or after h iterations. Both cases are covered by
a single explicit geometric bound on the final singleton cost. -/
theorem light_iterations (I : Instance V) (o : V) {S : List V} {s T : ℝ}
    (hd : S.Nodup) (hf : S ⊆ I.vertices) (ho : o ∈ I.vertices)
    (hne : o ∉ S) (hpo : I.p o = 1) (hB : B I ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : ∀ v ∈ S, I.p v ≤ s)
    (hrad : ∀ v ∈ S, I.D.d o v + I.D.d v o ≤ 4)
    (hT : 400 ≤ T) (hsmall : 2 * ((S.length:ℝ)^3 * s^50) ≤ 1 / 4)
    (h : ℕ) :
    ∃ l : List V, l.Perm S ∧ depotCost I o l ≤
      h * (8 + 16 * mass I.p S * s^2) + 4 * (T + (1-s/800)^h * mass I.p S) := by
  have hq : 0 ≤ 1-s/800 := by linarith
  induction h generalizing S with
  | zero =>
    refine ⟨S, .refl _, ?_⟩
    rw [Nat.cast_zero, zero_mul, pow_zero, one_mul]
    linarith [singleton_bound I o S hf hrad]
  | succ h ih =>
    have hm := mass_nonneg I.pos S
    by_cases ht : mass I.p S ≤ T
    · refine ⟨S, .refl _, ?_⟩
      have h₁ : 0 ≤ ((h+1:ℕ):ℝ) * (8 + 16 * mass I.p S * s^2) := by positivity
      have h₂ := mul_nonneg (pow_nonneg hq (h+1)) hm
      linarith [singleton_bound I o S hf hrad]
    have hdiam : ∀ v ∈ S, ∀ u ∈ S, I.D.d v u ≤ 8 := by
      intro v hv u hu
      linarith [hrad v hv, hrad u hu, I.D.tri v o u, I.D.pos o v, I.D.pos u o]
    obtain ⟨l,hl,hlS,hprogress,hcost⟩ :=
      normalized_light_step I o hd hf ho hne hpo hB hs hp hdiam
        (show 400 ≤ mass I.p S by linarith) rfl hsmall
    obtain ⟨r,hr,hperm⟩ := residual S l hd hl hlS
    have hsmall' : 2 * ((r.length:ℝ)^3 * s^50) ≤ 1 / 4 :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg r.length) (Nat.cast_le.mpr hr.length_le) 3)
          (pow_nonneg hs 50)) (by norm_num)) hsmall
    obtain ⟨order, hord, hprice⟩ := ih (hd.sublist hr) (List.Subset.trans hr.subset hf)
      (fun h => hne (hr.subset h)) (fun v hv => hp v (hr.subset hv))
      (fun v hv => hrad v (hr.subset hv)) hsmall'
    refine ⟨l ++ order, (hord.append_left l).trans hperm, ?_⟩
    have he := mass_perm I.p hperm
    rw [mass_append] at he
    have hdec : mass I.p r ≤ (1-s/800) * mass I.p S := by linarith
    have h₁ := mul_le_mul_of_nonneg_left hdec (pow_nonneg hq h)
    have h₂ := mul_le_mul_of_nonneg_right
      (mass_mono I.pos (hd.sublist hr) hr.subset) (show 0 ≤ (h:ℝ) * s^2 by positivity)
    rw [Nat.cast_succ, pow_succ (1-s/800) h]
    linarith only [batches I o l order, hcost, hprice, h₁, h₂]

/-- No logarithms are required to prove the block-halving estimate. -/
private theorem half_power {s : ℝ} {b : ℕ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hb : 800 ≤ b*s) : 2 * (1-s/800)^b ≤ 1 := by
  have hq : 0 ≤ 1-s/800 := by linarith
  have hlin : ∀ i : ℕ, 1 + i * (s/800) ≤ (1+s/800)^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hi := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+s/800 by positivity)
      have hn : 0 ≤ (i:ℝ) * s^2 := by positivity
      rw [Nat.cast_succ, pow_succ]
      linarith
  have h₁ : 2 ≤ (1+s/800)^b := by linarith [hlin b]
  refine le_trans (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hq b)) ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) hq) (by linarith [sq_nonneg s])

/-- If the initial mass is at most T·2^r and b·s ≥ 800, then br
iterations suffice. Taking s=L/T makes br=O(T) in the paper's regime. -/
theorem light_remainder (I : Instance V) (o : V) {S : List V} {s T : ℝ}
    (hd : S.Nodup) (hf : S ⊆ I.vertices) (ho : o ∈ I.vertices)
    (hne : o ∉ S) (hpo : I.p o = 1) (hB : B I ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : ∀ v ∈ S, I.p v ≤ s)
    (hrad : ∀ v ∈ S, I.D.d o v + I.D.d v o ≤ 4)
    (hT : 400 ≤ T) (hsmall : 2 * ((S.length:ℝ)^3 * s^50) ≤ 1 / 4)
    {b r : ℕ} (hb : 800 ≤ b*s) (hr : mass I.p S ≤ T*2^r) :
    ∃ l : List V, l.Perm S ∧ depotCost I o l ≤
      (b:ℝ) * r * (8 + 16 * mass I.p S * s^2) + 8*T := by
  obtain ⟨l,hl,hcost⟩ := light_iterations I o hd hf ho hne hpo hB hs hs' hp hrad hT hsmall (b*r)
  refine ⟨l,hl,?_⟩
  have hq : 0 ≤ 1-s/800 := by linarith
  have hh : (2 * (1-s/800)^b)^r ≤ 1 :=
    pow_le_one₀ (by positivity) (half_power hs hs' hb)
  rw [mul_pow, ← pow_mul] at hh
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ T by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hr (pow_nonneg hq (b*r))
  rw [Nat.cast_mul] at hcost
  linarith only [hcost,h₁,h₂]

/-- Linear form of the light remainder. A dyadic height r with
M ≤ T·2^r and r ≤ 2Ts suffices. The usual choice s = log(n)/T
and M = O(T²/log²(n)) makes the bound A on M·s² absolute. -/
theorem light_linear (I : Instance V) (o : V) {S : List V} {s T A : ℝ}
    (hd : S.Nodup) (hf : S ⊆ I.vertices) (ho : o ∈ I.vertices)
    (hne : o ∉ S) (hpo : I.p o = 1) (hB : B I ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : ∀ v ∈ S, I.p v ≤ s)
    (hrad : ∀ v ∈ S, I.D.d o v + I.D.d v o ≤ 4)
    (hT : 400 ≤ T) (hsmall : 2 * ((S.length:ℝ)^3 * s^50) ≤ 1 / 4)
    {r : ℕ} (hr : mass I.p S ≤ T*2^r) (hr' : (r:ℝ) ≤ 2*T*s)
    (hA : mass I.p S * s^2 ≤ A) :
    ∃ l : List V, l.Perm S ∧ depotCost I o l ≤ (1602*(8+16*A)+8)*T := by
  have ht : 0 ≤ T := by linarith
  have ha : 0 ≤ A := le_trans (mul_nonneg (mass_nonneg I.pos S) (sq_nonneg s)) hA
  by_cases hstop : mass I.p S ≤ T
  · exact ⟨S, .refl _, by linarith [singleton_bound I o S hf hrad, mul_nonneg ha ht]⟩
  have hrpos : 0 < r := by
    by_contra hh
    rw [show r = 0 by omega, pow_zero, mul_one] at hr
    exact hstop hr
  have hrone : (1:ℝ) ≤ r := by exact_mod_cast hrpos
  have hn := mass_cap (xs := S) (p := I.p) (a := 1) (fun x _ => I.le x)
  have he : ∃ b : ℕ, 800 ≤ b*s := by
    refine ⟨1600*S.length, ?_⟩
    rw [Nat.cast_mul]
    have h' := mul_le_mul_of_nonneg_right (show T ≤ (S.length:ℝ) by linarith) hs
    norm_num
    linarith
  have hb := Nat.find_spec he
  have hbpos : 0 < Nat.find he := by
    by_contra hh
    rw [show Nat.find he = 0 by omega, Nat.cast_zero] at hb
    linarith
  have hb' := Nat.find_min he (m := Nat.find he - 1) (by omega)
  rw [Nat.cast_sub hbpos, Nat.cast_one] at hb'
  have hbr : (Nat.find he:ℝ) * r ≤ 1602*T := by
    have h₁ := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (Nat.find he))
    have h₂ := mul_le_mul_of_nonneg_right (show (Nat.find he:ℝ)*s ≤ 801 by linarith) ht
    linarith
  obtain ⟨l,hperm,hcost⟩ :=
    light_remainder I o hd hf ho hne hpo hB hs hs' hp hrad hT hsmall hb hr
  have hm := mass_nonneg I.pos S
  have hx := mul_le_mul hbr (show 8+16*mass I.p S*s^2 ≤ 8+16*A by linarith)
    (by positivity) (by positivity)
  exact ⟨l,hperm,by linarith only [hcost,hx]⟩

end Gap.Model
end
