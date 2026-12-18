import Gap.Geometry
import Gap.Partition

/-!
# The simultaneous reference-sample argument

Choose the shortest reference tour by a fixed rule. A single partition
is chosen before sampling. We lower bound the probability of the regular
samples without conditioning the product law on any network or endpoint.
-/
noncomputable section
open scoped Classical
namespace Gap.Target
open Gap.Model Gap.Windows

variable {I : Instance ℕ} {o : ℕ} {s : List ℕ} {T L k : ℝ} {g : ℕ}

def tour (I : Instance ℕ) (o : ℕ) (s w : List ℕ) : List ℕ :=
  best (onSample w s) (fun l => walk I.D o l o)

theorem tour_perm (I : Instance ℕ) (o : ℕ) (s w : List ℕ) :
    (tour I o s w).Perm (onSample w s) := best_perm _ _

theorem tour_inside (I : Instance ℕ) (o : ℕ) (s w : List ℕ) :
    tour I o s w ⊆ s ∧ tour I o s w ⊆ w := by
  exact ⟨(tour_perm I o s w).subset.trans List.filter_sublist.subset,
    fun _ h => of_decide_eq_true (List.mem_filter.mp ((tour_perm I o s w).subset h)).2⟩

def Regular (I : Instance ℕ) (o : ℕ) (s : List ℕ) (L : ℝ) (b : ℕ → ℕ)
    (w : List ℕ) : Prop :=
  let r := tour I o s w
  let M := mass I.p s
  w.Sublist I.vertices ∧ M ≤ 2*(r.length:ℝ) ∧ (r.length:ℝ) ≤ 2*M ∧
  walk I.D o r o ≤ 4 ∧ (Tracks.decreases b 0 r : ℝ) ≤ L^5

theorem markov (I : Instance ℕ) {f : List ℕ → ℝ} (hn : ∀ w, 0 ≤ f w)
    {a c : ℝ} (ha : 0 < a) (he : mean I.p I.vertices f ≤ a*c) :
    prob I.p I.vertices (fun w => a < f w) ≤ c := by
  apply le_of_mul_le_mul_left _ ha
  rw [prob, ← mean_scale]
  refine le_trans (mean_mono I _ ?_) he
  intro w
  by_cases hw : a < f w
  · simpa [event,hw] using hw.le
  · simpa [event,hw] using hn w

/-- The count tail holds for the tour, as a permutation of the sample
restricted to s. -/
theorem count_tail (h : Input I o s T L k g) (hm : 400 ≤ mass I.p s) :
    prob I.p I.vertices (fun w => ¬ (mass I.p s ≤ 2*((tour I o s w).length:ℝ) ∧
      ((tour I o s w).length:ℝ) ≤ 2*mass I.p s)) ≤ 1/16 := by
  let M := mass I.p s
  have aux : ∀ l : List ℕ, l ⊆ I.vertices → mass (law I).p l = mass I.p l := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons v l ih =>
      intro sub
      rw [mass, mass, actual_p I (sub (by simp)), ih (List.cons_subset.mp sub).2]
  have e : mass (law I).p s = M := aux s h.clients
  have hv := count_variance (window_service I) h.distinct e
  have hm' : 400 ≤ M := hm
  have mp : 0 < M := by linarith
  have p := markov I (fun w => sq_nonneg (mass (bit sampled w) s - M))
    (a:=M^2/4) (c:=1/16) (by positivity)
    (le_trans hv (by nlinarith only [hm',mul_le_mul_of_nonneg_right hm' mp.le]))
  refine le_trans ((law I).mono ?_) p
  intro w bad
  rw [active_count]
  change M ^ 2 / 4 < (((onSample w s).length:ℝ) - M) ^ 2
  rw [← (tour_perm I o s w).length_eq]
  change ¬ (M ≤ 2*((tour I o s w).length:ℝ) ∧ ((tour I o s w).length:ℝ) ≤ 2*M) at bad
  rcases not_and_or.mp bad with a|a
  · have h₁ := not_le.mp a
    nlinarith only [mul_pos (sub_pos.mpr h₁)
      (show 0 < 3*M - 2*((tour I o s w).length:ℝ) by linarith)]
  · have h₁ := not_le.mp a
    nlinarith only [mul_pos (sub_pos.mpr h₁) (show 0 < ((tour I o s w).length:ℝ) by linarith),
      sq_nonneg M]

theorem regular_probability (h : Input I o s T L k g) (hm : 400 ≤ mass I.p s)
    (b : ℕ → ℕ)
    (hb : mean I.p I.vertices (fun w => (Tracks.decreases b 0 (tour I o s w) : ℝ))
      ≤ L^5 / 16) :
    5/8 ≤ prob I.p I.vertices (Regular I o s L b) := by
  let A := fun w => ¬ List.Sublist w I.vertices
  let B₁ := fun w => ¬ (mass I.p s ≤ 2*((tour I o s w).length:ℝ) ∧
    ((tour I o s w).length:ℝ) ≤ 2*mass I.p s)
  let C := fun w => 4 < walk I.D o (tour I o s w) o
  let E := fun w => L^5 < (Tracks.decreases b 0 (tour I o s w) : ℝ)
  let μ := law I
  have ha : μ.P A = 0 := by
    refine (mean_congr I.p I.vertices (event A) (fun _ => 0) ?_).trans (mean_const ..)
    intro w hw
    simp [event, A, hw]
  have hc : μ.P C ≤ 1/4 := by
    have he : mean I.p I.vertices (fun w => walk I.D o (tour I o s w) o) ≤ 1 :=
      (reference_mean I o h.distinct h.clients h.depot h.miss h.certain).trans h.normalized.le
    exact markov I (fun _ => Route.nonneg _ _ _ _) (by norm_num) (by linarith only [he])
  have he : μ.P E ≤ 1/16 := by
    have : 0 < L := by linarith [h.growth]
    exact markov I (fun _ => Nat.cast_nonneg _) (by positivity) (by linarith only [hb])
  have h₁ : μ.P B₁ ≤ 1/16 := count_tail h hm
  have h₂ : μ.P (fun w => ¬Regular I o s L b w) ≤ μ.P A + (μ.P B₁ + (μ.P C + μ.P E)) := by
    refine le_trans (μ.mono (F := fun w => A w ∨ B₁ w ∨ C w ∨ E w) ?_)
      ((μ.union_le _ _).trans (add_le_add le_rfl
      ((μ.union_le _ _).trans (add_le_add le_rfl (μ.union_le _ _)))))
    intro w bad
    by_cases ha : A w
    · exact Or.inl ha
    by_cases hb : B₁ w
    · exact Or.inr (Or.inl hb)
    by_cases hc : C w
    · exact Or.inr (Or.inr (Or.inl hc))
    by_cases he : E w
    · exact Or.inr (Or.inr (Or.inr he))
    unfold A at ha
    unfold B₁ at hb
    exact False.elim (bad ⟨not_not.mp ha,(not_not.mp hb).1,(not_not.mp hb).2,
      not_lt.mp hc,not_lt.mp he⟩)
  rw [μ.compl] at h₂
  change 5/8 ≤ μ.P _
  linarith only [ha,hc,he,h₁,h₂]

end Gap.Target
