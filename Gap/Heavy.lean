import Gap.WindowProduct
import Gap.Force
import Gap.Color

/-!
# Heavy customers in the real product model

We first compare the cost of a random color class to the expected adaptive
optimum. Both inclusion probabilities and the list of trials can increase
without decreasing the expected restricted depot optimum. The support
comparison does not require the heavy list to be in the instance order.
-/

noncomputable section
namespace Gap.Heavy
open Gap.Model
variable {V : Type}

/-- The Bernoulli recursion is invariant under a reordering of trials
when the observable depends only on the set of selected points. -/
theorem mean_perm (p : V → ℝ) {l r : List V} (h : l.Perm r)
    (f : List V → ℝ) (symm : ∀ s t : List V, s.Perm t → f s = f t) :
    mean p l f = mean p r f := by
  induction h generalizing f with
  | nil => rfl
  | cons x _ ih =>
    rw [mean, mean, ih f symm,
      ih (fun s => f (x :: s)) (fun s t hst => symm _ _ (hst.cons x))]
  | swap x y xs =>
    have e : (fun s => f (y :: x :: s)) = fun s => f (x :: y :: s) :=
      funext fun s => symm _ _ (List.Perm.swap x y s)
    simp only [mean, e]
    ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ _ symm).trans (ih₂ _ symm)

/-- Adding trials can only increase the mean of an inclusion-monotone
observable. -/
theorem mean_sublist (I : Instance V) {l r : List V} (h : l.Sublist r)
    (f : List V → ℝ) (mono : ∀ s t : List V, s ⊆ t → f s ≤ f t) :
    mean I.p l f ≤ mean I.p r f := by
  induction h generalizing f with
  | slnil => exact le_rfl
  | @cons a b x _ ih =>
    have he : mean I.p b f ≤ mean I.p b (fun s => f (x :: s)) :=
      mean_mono I b (fun s => mono s _ (List.subset_cons_of_subset x (List.Subset.refl s)))
    have hmul := mul_le_mul_of_nonneg_left he (I.pos x)
    rw [mean]
    linarith only [ih _ mono, hmul]
  | cons₂ x _ ih =>
    rw [mean, mean]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih f mono) (sub_nonneg.mpr (I.le x)))
      (mul_le_mul_of_nonneg_left
        (ih (fun s => f (x :: s)) (fun _ _ hst => mono _ _ (List.cons_subset_cons x hst)))
        (I.pos x))

theorem mean_subset (I : Instance V) {l r : List V} (nd : l.Nodup) (sub : l ⊆ r)
    (f : List V → ℝ) (mono : ∀ s t : List V, s ⊆ t → f s ≤ f t) :
    mean I.p l f ≤ mean I.p r f := by
  obtain ⟨u, hu, hsub⟩ := List.subperm_iff.mp (nd.subperm sub)
  refine (mean_sublist I hsub f mono).trans_eq (mean_perm I.p hu f ?_)
  intro s t h
  exact le_antisymm (mono s t h.subset) (mono t s h.symm.subset)

variable [DecidableEq V]

/-- Adaptive cost for the vertices of l hit by a set s. -/
def restricted (I : Instance V) (o : V) (l s : List V) : ℝ :=
  minCost (onSample s l) (fun r => walk I.D o r o)

theorem restricted_mono (I : Instance V) (o : V) (l : List V)
    (s t : List V) (h : s ⊆ t) : restricted I o l s ≤ restricted I o l t := by
  let cost (r : List V) := walk I.D o r o
  let r := best (onSample t l) cost
  have hu : (onSample s r).Perm (onSample s l) := by
    rw [← nested h l]
    exact (best_perm (onSample t l) cost).filter _
  exact (min_le _ cost _ hu).trans (Route.shortcut _ List.filter_sublist _ _)

/-- The uniform random color class has marginal activation 1/K,
below every heavy customer's actual probability. -/
theorem color_budget (I : Instance V) (o : V) (ho : o ∈ I.vertices) (hp : I.p o = 1)
    (l : List V) (nd : l.Nodup) (sub : l ⊆ I.vertices) (miss : o ∉ l)
    {K : ℕ} (hk : 1 ≤ K) (hi : ∀ x ∈ l, 1 / (K:ℝ) ≤ I.p x) :
    mean (fun _ => 1 / (K : ℝ)) l (restricted I o l) ≤ B I := by
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  let J : Instance V :=
    { I with
      p := fun _ => 1 / (K : ℝ)
      pos := fun _ => by positivity
      le := fun _ => one_div_le_one_div_of_le zero_lt_one hK |>.trans (by simp) }
  have hu : mean J.p l (restricted I o l) ≤ mean I.p l (restricted I o l) :=
    larger_means J I l hi (fun s t hst => restricted_mono I o l s t hst.subset)
  exact hu.trans ((mean_subset I nd sub _ (restricted_mono I o l)).trans
    (reference_mean I o nd sub ho miss hp))

theorem depot_le_walk (I : Instance V) (o : V) (r : List V) :
    depotCost I o r ≤ walk I.D o r o := by
  unfold depotCost
  rw [← mean_const I.p I.vertices (walk I.D o r o)]
  exact mean_mono I _ (fun _ => Route.shortcut _ List.filter_sublist _ _)

/-- Choose the best order through each color class before any customers
are sampled, then concatenate the orders. The depot need not be inserted
between successive classes in the resulting list. -/
theorem join_bins (I : Instance V) (o : V) (l : List V) (nd : l.Nodup)
    (bins : List (List V)) (bn : bins.flatten.Nodup) (bs : bins.flatten ⊆ l) :
    ∃ r, r.Perm bins.flatten ∧ depotCost I o r ≤ (bins.map (restricted I o l)).sum := by
  induction bins with
  | nil =>
    exact ⟨[], .refl _, by simp [depotCost, onSample, walk, I.D.self, mean_const]⟩
  | cons s bins ih =>
    rw [List.flatten_cons] at bn bs ⊢
    obtain ⟨hs, hrest, _⟩ := List.nodup_append.mp bn
    have hsub : s ⊆ l := fun _ hx => bs (List.mem_append.mpr (.inl hx))
    obtain ⟨r, hr, hcost⟩ := ih hrest (fun _ hx => bs (List.mem_append.mpr (.inr hx)))
    have hperm : (onSample s l).Perm s := by
      apply (List.perm_ext_iff_of_nodup (nd.filter _) hs).mpr
      intro x
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    let u := best (onSample s l) (fun a => walk I.D o a o)
    have hu : u.Perm s := (best_perm _ _).trans hperm
    refine ⟨u ++ r, hu.append hr, ?_⟩
    rw [List.map_cons, List.sum_cons]
    exact (batches I o u r).trans (add_le_add (depot_le_walk I o u) hcost)

/-- A fixed permutation of all heavy customers with expected depot cost
at most K times the expected adaptive optimum of the full instance. -/
theorem heavy (I : Instance V) (o : V) (ho : o ∈ I.vertices) (hp : I.p o = 1)
    (l : List V) (nd : l.Nodup) (sub : l ⊆ I.vertices) (miss : o ∉ l)
    {K : ℕ} (hk : 1 ≤ K) (hi : ∀ x ∈ l, 1 / (K:ℝ) ≤ I.p x) :
    ∃ r, r.Perm l ∧ depotCost I o r ≤ K * B I := by
  obtain ⟨bins, _, hperm, hsum⟩ := Color.color hk (restricted I o l) l
  obtain ⟨r, hr, hc⟩ := join_bins I o l nd bins (hperm.nodup_iff.mpr nd) hperm.subset
  exact ⟨r, hr.trans hperm, (hc.trans hsum).trans (mul_le_mul_of_nonneg_left
    (color_budget I o ho hp l nd sub miss hk hi) (Nat.cast_nonneg K))⟩

end Gap.Heavy
