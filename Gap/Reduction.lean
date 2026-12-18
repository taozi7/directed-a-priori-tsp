import Gap.Geometry
import Gap.Batch
import Gap.Bands
import Gap.Round
import Gap.Scales
import Gap.Cubic
import Gap.Lower

/-!
# From the local batch target to the logarithmic upper bound

This reduction takes the local theorem from Gap.Batch as an argument.
Gap.Extraction supplies its proof. In particular
rounding, the division into bands, exhaustion, and the small residual case
are part of the implication.
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows

/-- Only the rounded value of g is ever needed. -/
theorem local_of_batch {L₀ : ℕ}
    (batch : ∀ I o s T L k g, (L₀:ℝ) ≤ L → Input I o s T L k g → Success I o s L k g)
    (I : Instance ℕ) (o : ℕ) (ho : o ∈ I.vertices) (hp : I.p o = 1)
    (hb : B I = 1) {T L : ℝ} {J : ℕ} (start : (L₀:ℝ) ≤ L)
    (ht : 400 ≤ T) (hl : 128 ≤ L) (lt : L ≤ T)
    (lg : L = (Nat.log 2 I.vertices.length : ℝ))
    (size : (I.vertices.length:ℝ) ≤ T^3*L) (fit : T^3*L ≤ 8*(I.vertices.length:ℝ))
    (jcap : (2:ℝ)^J ≤ 2*L) (S : List ℕ) (nd : S.Nodup) (sub : S ⊆ I.vertices)
    (miss : o ∉ S) (rad : ∀ v ∈ S, Far.radius I o v ≤ 4) :
    Bands.Local I o 40000 100000000 T L J S := by
  intro j hj l sl probs cutoff
  let k := T*2^j
  have tpos : 0 < T := by linarith
  have lpos : 0 < L := by linarith
  have tk : T ≤ k := le_mul_of_one_le_right tpos.le (one_le_pow₀ (by norm_num))
  have kp : 0 < k := tpos.trans_le tk
  have small : k ≤ 2*T*L := by
    have h := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj.le).trans jcap
    exact (mul_le_mul_of_nonneg_left h tpos.le).trans_eq (by ring)
  have nl := nd.sublist sl
  have inside := sl.subset.trans sub
  have mlo : 0 < mass I.p l := lt_of_lt_of_le (by unfold Dyadic.cutoff; positivity) cutoff
  have mhi : mass I.p l ≤ T^3*L/k := by
    refine (mass_cap (p := I.p) (xs := l) (fun v h => (probs v h).2)).trans ?_
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right
      ((Nat.cast_le.mpr (nl.subperm inside).length_le).trans size) kp.le
  obtain ⟨g, hg, gs, lo, hi⟩ := Round.rounded T L k (mass I.p l)
    (by linarith) tpos tk small mlo cutoff mhi ⟨_,lg⟩
  obtain ⟨a, ha, na, progress, price⟩ := batch I o l T L k g start
    ⟨hb,ho,hp,nl,inside,(fun h => miss (sl.subset h)),(fun v h => rad v (sl.subset h)),
     ht,hl,lt,lg,size,fit,tk,small,probs,cutoff,hg,gs⟩
  refine ⟨a, g, u g, ha, na, Nat.cast_pos.mpr hg, lo, hi, Round.log_bound g hg, ?_, price⟩
  linarith only [progress]

def C₀ : ℝ := 2600*100000000*40000 + 307212

/-- The heavy threshold is 1/(2T). The final residual of mass at most
2T² is processed by the unconditional thin-customer induction with K=2T. -/
theorem normalized {L₀ : ℕ}
    (batch : ∀ I o s T L k g, (L₀:ℝ) ≤ L → Input I o s T L k g → Success I o s L k g)
    (I : Instance ℕ) (o : ℕ) (ho : o ∈ I.vertices) (hp : I.p o = 1)
    (hb : B I = 1) {T J H : ℕ} {L : ℝ} (start : (L₀:ℝ) ≤ L)
    (ht : 400 ≤ T) (hl : 128 ≤ L) (lt : L ≤ T)
    (lg : L = (Nat.log 2 I.vertices.length : ℝ))
    (size : (I.vertices.length:ℝ) ≤ (T:ℝ)^3*L)
    (fit : (T:ℝ)^3*L ≤ 8*(I.vertices.length:ℝ))
    (jlo : L ≤ (2:ℝ)^J) (jcap : (2:ℝ)^J ≤ 2*L) (hj : (J:ℝ) ≤ L)
    (hH : L^9 < (2:ℝ)^H) :
    P I ≤ C₀*T := by
  let K := 2*T
  have kdef : (K:ℝ) = 2*T := by unfold K; push_cast; rfl
  have ht' : (400:ℝ) ≤ T := by exact_mod_cast ht
  have hk : (400:ℝ) ≤ K := by linarith
  have tpos : (0:ℝ) < T := by linarith
  obtain ⟨F,R,hperm,_,rad,diam,_,hc⟩ := Far.removal I o ho hp hb.le
  have ndall := hperm.nodup_iff.mpr I.nodup
  have nd : R.Nodup := (List.nodup_append.mp (List.nodup_cons.mp ndall).2).2.1
  have sub : R ⊆ I.vertices := fun _ h =>
    hperm.mem_iff.mp (List.mem_cons_of_mem o (List.mem_append_right F h))
  have miss : o ∉ R := fun h => (List.nodup_cons.mp ndall).1 (List.mem_append_right F h)
  let p : ℕ → Bool := fun v => decide (1/(K:ℝ) ≤ I.p v)
  let big := R.filter p
  let S := R.filter (fun v => !p v)
  have sh : big ⊆ R := List.filter_sublist.subset
  have ss : S ⊆ R := List.filter_sublist.subset
  obtain ⟨heavy, hh, ph⟩ := Heavy.heavy I o ho hp big (nd.filter p) (sh.trans sub)
    (fun h => miss (sh h)) (by unfold K; omega : 1 ≤ K)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have light : ∀ v ∈ S, I.p v ≤ 1/(K:ℝ) := by
    intro v hv
    have hn : ¬ 1/(K:ℝ) ≤ I.p v := by simpa [p] using (List.mem_filter.mp hv).2
    exact (not_le.mp hn).le
  have nds : S.Nodup := nd.filter _
  have localB := local_of_batch batch I o ho hp hb start ht' hl lt lg size fit jcap S
    nds (ss.trans sub) (fun h => miss (ss h)) (fun v h => rad v (ss h))
  obtain ⟨l,r,perm,cost,mr⟩ := Bands.collect I o (by norm_num) (by norm_num)
    tpos (by linarith) jlo hj hH size S nds (ss.trans sub)
    (fun v h => (light v h).trans (one_div_le_one_div_of_le tpos (by linarith))) localB
  have sr : r ⊆ S := fun _ h => perm.mem_iff.mp (List.mem_append_right _ h)
  have nr := (List.nodup_append.mp (perm.nodup_iff.mpr nds)).2.1
  have sr' := sr.trans ss
  have size' : (I.vertices.length:ℝ) ≤ (K:ℝ)^4 := by
    refine size.trans ((mul_le_mul_of_nonneg_left lt (by positivity)).trans ?_)
    rw [← pow_succ]
    exact pow_le_pow_left₀ tpos.le (by linarith) _
  have q : ((↑(6400*K) : ℝ) / 6400) = K := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; ring
  obtain ⟨tail,pt,ct⟩ := Cubic.thin I o ho hp hb.le hk size' (6400*K) q.le r nr
    (sr'.trans sub) (fun h => miss (sr' h)) (fun v h => rad v (sr' h))
    (fun v h u hu => diam v (List.mem_cons_of_mem o (sr' h)) u (List.mem_cons_of_mem o (sr' hu)))
    (fun v h => light v (sr h)) (by rw [q, kdef]; nlinarith only [mr,sq_nonneg (T:ℝ)])
  have full : (heavy ++ (l ++ tail)).Perm R :=
    (hh.append ((pt.append_left l).trans perm)).trans (List.filter_append_perm p R)
  have hi := (hc _ full).trans (add_le_add_left (batches I o heavy (l ++ tail)) _)
  rw [Nat.cast_mul, Nat.cast_ofNat, kdef] at ct
  rw [hb, kdef] at ph
  unfold C₀
  linarith only [hi, ph, ct, cost, batches I o l tail, ht']

/-- A quantitative reduction, retaining the exact scale and constant. -/
theorem upper_fixed {L₀ : ℕ}
    (steps : ∀ I o s T L k g, (L₀:ℝ) ≤ L → Input I o s T L k g → Success I o s L k g)
    (I : Instance ℕ) (hn : 2^(max L₀ 128) ≤ I.vertices.length) :
    (Nat.log 2 I.vertices.length:ℝ) * P I ^ 3 ≤ (6*C₀)^3*8 * I.vertices.length * B I ^ 3 := by
  let b := max L₀ 128
  have big : 128 ≤ b := le_max_right _ _
  have pos : 1 ≤ C₀ := by norm_num [C₀]
  change 2^b ≤ I.vertices.length at hn
  let L := Nat.log 2 I.vertices.length
  obtain ⟨T,J,H,hL,ht,hlt,hsize,hfit,jlo,jhi,hj,hH⟩ := Scales.choose_for big hn
  have fit : (T:ℝ)^3*L ≤ 8*(I.vertices.length:ℝ) := by exact_mod_cast hfit
  have tc : (400:ℝ) ≤ T := by exact_mod_cast ht
  have price : P I ≤ 6*(C₀*T)*B I := by
    apply Cubic.transfer I (one_le_mul_of_one_le_of_one_le pos (by linarith))
    intro X eq hb o ho hp
    apply normalized (J:=J) (H:=H) (L:=(L:ℝ)) steps X o ho hp hb
    · exact Nat.cast_le.mpr ((le_max_left L₀ 128).trans hL)
    · exact ht
    · exact_mod_cast big.trans hL
    · exact_mod_cast hlt
    · rw [eq]
    · rw [eq]; exact_mod_cast hsize
    · rw [eq]; exact fit
    · exact_mod_cast jlo
    · exact_mod_cast jhi
    · exact_mod_cast hj
    · exact_mod_cast hH
  have hp := (sandwich I).1.trans (sandwich I).2.1
  have hb := B_nonneg I
  have cp : 0 < C₀ := by linarith
  calc
    _ ≤ (L:ℝ) * (6*(C₀*T)*B I)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp price 3) (Nat.cast_nonneg _)
    _ = ((6*C₀)^3 * B I^3) * ((T:ℝ)^3 * L) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left fit
      (by positivity : 0 ≤ (6*C₀)^3 * B I^3)).trans_eq (by ring)

theorem upper_at {L₀ : ℕ} (hl : 128 ≤ L₀)
    (steps : ∀ I o s T L k g, (L₀:ℝ) ≤ L → Input I o s T L k g → Success I o s L k g)
    (I : Instance ℕ) (hn : 2^L₀ ≤ I.vertices.length) :
    (Nat.log 2 I.vertices.length:ℝ) * P I ^ 3 ≤ (6*C₀)^3*8 * I.vertices.length * B I ^ 3 :=
  upper_fixed steps I (by rwa [max_eq_left hl])

theorem upper_of_batch (batch : BatchLemma) : Upper := by
  obtain ⟨L₀, steps⟩ := batch
  refine ⟨(6*C₀)^3*8, by norm_num [C₀], 2^(max L₀ 128), ?_,
    fun I hn _ => upper_fixed steps I hn⟩
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 1 ≤ max L₀ 128)

theorem tight_of_batch (batch : BatchLemma) : Tight :=
  ⟨upper_of_batch batch, Gap.lowerEqual⟩

theorem tight_of_geometry (geometry : Geometry) : Tight :=
  tight_of_batch (batch_of_geometry geometry)

end Gap.Target
