import Gap.Dyadic

/-!
# Summation across disjoint probability bands

Each band is exhausted by `Dyadic.exhaust` on the actual filtered list.
Successful orders are concatenated, retaining a separate list of leftovers.
Permutation witnesses establish coverage without any repeated customer.
-/
noncomputable section
namespace Gap.Bands
open Model Windows Dyadic
variable {V : Type} [DecidableEq V]

/-- Local obligation at each possible band and each eligible sublist.
The conditional statements below do not supply these batches. -/
def Local (I : Instance V) (o : V) (A β T L : ℝ) (J : ℕ) (S : List V) : Prop :=
  ∀ j < J, ∀ l : List V, l.Sublist S →
    (∀ v ∈ l, 1 / (2 * (T * 2^j)) < I.p v ∧ I.p v ≤ 1 / (T * 2^j)) →
    cutoff T L ≤ mass I.p l → Available I o A β T L j l

omit [DecidableEq V] in
private theorem regroup (a b c d : List V) :
    ((a ++ c) ++ (b ++ d)).Perm ((a ++ b) ++ (c ++ d)) := by
  have h := ((List.perm_append_comm (l₁ := c) (l₂ := b)).append_right d).append_left a
  simpa only [List.append_assoc] using h

/-- Start at j, process n further bands, then leave the tail below band J.
A completed band leaves less than one cutoff of mass. The geometric
coefficient on the processed cost decreases by exactly 9/10 per band. -/
private theorem suffix (I : Instance V) (o : V) {A β T L : ℝ} {J H : ℕ}
    (ha : 0 ≤ A) (hb : 0 ≤ β) (ht : 0 < T) (hl : 1 ≤ L)
    (hJ : L ≤ (2:ℝ)^J) (hH : L^9 < (2:ℝ)^H)
    (size : (I.vertices.length:ℝ) ≤ T^3*L)
    (S : List V) (nd : S.Nodup) (sub : S ⊆ I.vertices)
    (batch : Local I o A β T L J S)
    (n j : ℕ) (hj : j+n = J) (s : List V) (hs : s.Sublist S)
    (cap : ∀ v ∈ s, I.p v ≤ 1/(T*2^j)) :
    ∃ l rem : List V, (l ++ rem).Perm s ∧
      depotCost I o l ≤ 2600*β*A*T*Budget.r^j ∧
      mass I.p rem ≤ T^2 + n * cutoff T L := by
  have hp : 0 < L := by linarith
  have hr := Budget.rpos
  induction n generalizing j s with
  | zero =>
    have hj' : j = J := by omega
    subst j
    refine ⟨[], s, by simp, ?_, ?_⟩
    · simp only [depotCost, onSample, List.filter_nil, walk, I.D.self, mean_const]
      positivity
    · rw [Nat.cast_zero, zero_mul, add_zero]
      have hsize := (Nat.cast_le.mpr ((hs.nodup nd).subperm (hs.subset.trans sub)).length_le).trans size
      have hmass := initial_bound (I := I) ht hsize cap
      apply hmass.trans
      unfold top
      rw [pow_zero, mul_one, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hJ (sq_nonneg T)
  | succ n ih =>
    let take : V → Bool := fun v => decide (1/(2*(T*2^j)) < I.p v)
    let band := s.filter take
    let rest := s.filter fun v => !take v
    have h1 : band.Sublist s := List.filter_sublist
    have h2 : rest.Sublist s := List.filter_sublist
    have hband := h1.trans hs
    have hrest := h2.trans hs
    have prob : ∀ v ∈ band, 1/(2*(T*2^j)) < I.p v ∧ I.p v ≤ 1/(T*2^j) :=
      fun v hv => ⟨of_decide_eq_true (List.mem_filter.mp hv).2, cap v (h1.subset hv)⟩
    have next : ∀ v ∈ rest, I.p v ≤ 1/(T*2^(j+1)) := by
      intro v hv
      have hno : ¬ 1/(2*(T*2^j)) < I.p v := by simpa [take] using (List.mem_filter.mp hv).2
      rw [pow_succ, ← mul_assoc, mul_comm (T * 2^j)]
      exact le_of_not_gt hno
    have hsize : (band.length:ℝ) ≤ T^3*L :=
      (Nat.cast_le.mpr ((hband.nodup nd).subperm (hband.subset.trans sub)).length_le).trans size
    have b : Band I o A β T L j band :=
      ⟨ha, hb, ht, hp, hband.nodup nd,
        initial_bound ht hsize (fun v hv => (prob v hv).2),
        fun v hv => (prob v hv).1.le,
        fun l h => batch j (by omega) l (h.trans hband) (fun v hv => prob v (h.subset hv))⟩
    obtain ⟨zs,remain,hpack,hsmall,hprice⟩ := exhaust b (depth_sufficient ht hp hH j)
    obtain ⟨later,tail,hperm,hcost,hmass⟩ := ih (j+1) (by omega) rest hrest next
    let now := Budget.join (fun h => (zs h).flatMap Budget.Call.clients) H
    refine ⟨now ++ later, remain ++ tail, ?_, ?_, ?_⟩
    · exact (regroup now remain later tail).trans
        ((hpack.complete.append hperm).trans (List.filter_append_perm take s))
    · refine (batches I o now later).trans ((add_le_add hprice hcost).trans_eq ?_)
      rw [pow_succ]
      unfold Budget.r
      ring
    · rw [mass_append, Nat.cast_succ]
      linarith only [hsmall, hmass]

/-- Outer band summation. The terminal low-probability tail has mass
at most T² and all the incomplete bands together contribute at most T². -/
theorem collect (I : Instance V) (o : V) {A β T L : ℝ} {J H : ℕ}
    (ha : 0 ≤ A) (hb : 0 ≤ β) (ht : 0 < T) (hl : 1 ≤ L)
    (hJ : L ≤ (2:ℝ)^J) (hj : (J:ℝ) ≤ L) (hH : L^9 < (2:ℝ)^H)
    (size : (I.vertices.length:ℝ) ≤ T^3*L) (S : List V) (nd : S.Nodup)
    (sub : S ⊆ I.vertices) (low : ∀ v ∈ S, I.p v ≤ 1/T)
    (batch : Local I o A β T L J S) :
    ∃ l r : List V, (l ++ r).Perm S ∧ depotCost I o l ≤ 2600*β*A*T ∧
      mass I.p r ≤ 2*T^2 := by
  obtain ⟨l, r, perm, cost, leftover⟩ :=
    suffix I o ha hb ht hl hJ hH size S nd sub batch J 0 (by simp) S (.refl _)
      (by simpa using low)
  rw [pow_zero, mul_one] at cost
  have hp : 0 < L := by linarith
  have cap : (J:ℝ) * cutoff T L ≤ T^2 := by
    unfold cutoff
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (J:ℝ)]
    have hpow : L ≤ L^8 := by
      simpa using pow_le_pow_right₀ hl (by decide : (1:ℕ) ≤ 8)
    exact mul_le_mul_of_nonneg_left (hj.trans hpow) (sq_nonneg T)
  exact ⟨l, r, perm, cost, by linarith only [leftover,cap]⟩

end Gap.Bands
end
