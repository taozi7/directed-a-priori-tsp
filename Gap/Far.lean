import Gap.Product
import Gap.Force
import Gap.Budget

/-!
# Far customers (§3)

All probabilities and expectations refer to the full Bernoulli model.
We keep the original normalization when restricting a sample to the
remaining customers. The far list may be served in any fixed order.
-/

noncomputable section
namespace Gap.Far
open Gap.Model Gap.Occupancy Finset
variable {V : Type}

def radius (I : Instance V) (o v : V) := I.D.d o v + I.D.d v o

theorem radius_nonneg (I : Instance V) (o v : V) : 0 ≤ radius I o v :=
  add_nonneg (I.D.pos _ _) (I.D.pos _ _)

/-- Both directed arcs between designated vertices are paid for by a cycle.
Either designated vertex may occur first in its linear representation. -/
theorem cycle_radius (I : Instance V) {o v : V} {l : List V}
    (ho : o ∈ l) (hv : v ∈ l) : radius I o v ≤ cycle I.D l := by
  by_cases e : o = v
  · subst v
    simpa [radius, I.D.self] using Route.cycle_nonneg I.D l
  induction l with
  | nil => simp at ho
  | cons a l ih =>
    rcases List.mem_cons.mp ho with h | ho'
    · subst a
      have hv' := (List.mem_cons.mp hv).resolve_left (Ne.symm e)
      exact Route.shortcut I.D (List.singleton_sublist.mpr hv') o o
    rcases List.mem_cons.mp hv with h | hv'
    · subst a
      rw [radius, add_comm]
      exact Route.shortcut I.D (List.singleton_sublist.mpr ho') v v
    exact (ih ho' hv').trans (cycle_shortcut I.D ((List.Sublist.refl l).cons a))

theorem diameter (I : Instance V) {o v w : V}
    (hv : radius I o v ≤ 4) (hw : radius I o w ≤ 4) : I.D.d v w ≤ 8 := by
  unfold radius at *
  linarith only [hv, hw, I.D.tri v o w, I.D.pos o v, I.D.pos w o]

variable [DecidableEq V] (I : Instance V) (o : V)

theorem post_radius (ho : o ∈ I.vertices) {v : V} (hv : v ∈ I.vertices)
    {s : List V} (hs : v ∈ s) : radius I o v ≤ post I (o :: s) := by
  have h := best_perm (onSample (o :: s) I.vertices) (cycle I.D)
  exact cycle_radius I (h.mem_iff.mpr (by simp [onSample, ho]))
    (h.mem_iff.mpr (by simp [onSample, hv, hs]))

/-- Inserting a surely present depot in the sample preserves the mean. -/
theorem depot_mean (ho : o ∈ I.vertices) (hp : I.p o = 1) :
    mean I.p I.vertices (fun s => post I (o :: s)) = B I := by
  apply Budget.depot_congr I I.vertices o hp ho
  intro s hs
  have he : onSample (o :: s) I.vertices = onSample s I.vertices := by
    unfold onSample
    apply List.filter_congr
    intro v _
    by_cases h : v = o <;> simp [h, hs]
  unfold post
  rw [he]

def active (F : Finset V) (s : List V) := ∃ v ∈ F, trial v s = true

def alone (F : Finset V) (v : V) (s : List V) :=
  trial v s = true ∧ ¬active (F.erase v) s

theorem active_uses (F : Finset V) : Uses trial F (active F) := by
  intro s t h
  exact ⟨fun ⟨v,hv,e⟩ => ⟨v,hv,(h v hv).symm.trans e⟩,
    fun ⟨v,hv,e⟩ => ⟨v,hv,(h v hv).trans e⟩⟩

theorem active_prob (ho : o ∈ I.vertices) (hp : I.p o = 1)
    (hb : B I ≤ 1) (F : Finset V) (sub : ∀ v ∈ F, v ∈ I.vertices)
    (far : ∀ v ∈ F, 4 < radius I o v) :
    (law I).P (active F) ≤ 1/4 := by
  have h : 4 * prob I.p I.vertices (active F) ≤ B I := by
    rw [prob, ← mean_scale, ← depot_mean I o ho hp]
    apply mean_mono I
    intro s
    by_cases hs : active F s
    · obtain ⟨v,hv,hvs⟩ := hs
      have hs' : active F s := ⟨v,hv,hvs⟩
      rw [event, if_pos hs', mul_one]
      exact (far v hv).le.trans (post_radius I o ho (sub v hv) (by simpa [trial] using hvs))
    · rw [event, if_neg hs, mul_zero]
      exact Route.cycle_nonneg _ _
  change prob I.p I.vertices (active F) ≤ _
  linarith

/-- The sole-hit event factors over {v} and F minus {v}. -/
theorem alone_prob (F : Finset V) (hF : (law I).P (active F) ≤ 1/4)
    {v : V} (hv : v ∈ I.vertices) :
    (3/4) * I.p v ≤ (law I).P (alone F v) := by
  have he : Uses trial (F.erase v) (fun s => ¬ active (F.erase v) s) :=
    fun s t h => not_congr (active_uses _ s t h)
  have hd : Disjoint ({v} : Finset V) (F.erase v) :=
    disjoint_singleton_left.mpr (not_mem_erase _ _)
  have hm : (law I).P (active (F.erase v)) ≤ (law I).P (active F) :=
    (law I).mono (fun _ ⟨w,hw,e⟩ => ⟨w,(mem_erase.mp hw).2,e⟩)
  have h := (law I).indep hd ((law I).coord_uses v (fun b => b = true)) he
  rw [(law I).compl] at h
  change (law I).P (alone F v) = (law I).p v * (1 - (law I).P (active (F.erase v))) at h
  rw [h, actual_p I hv, mul_comm (3/4:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (I.pos v)

/-- The mutually exclusive singleton charges are pointwise dominated by
one optimal tour through the depot. -/
theorem charge (ho : o ∈ I.vertices) (F : Finset V)
    (sub : ∀ v ∈ F, v ∈ I.vertices) (s : List V) :
    (∑ v ∈ F, radius I o v * event (alone F v) s) ≤ post I (o::s) := by
  by_cases h : ∃ v ∈ F, alone F v s
  · obtain ⟨v,hv,ha⟩ := h
    rw [sum_eq_single_of_mem v hv, event, if_pos ha, mul_one]
    · exact post_radius I o ho (sub v hv) (by simpa [trial] using ha.1)
    · intro w hw hn
      have h0 : ¬ alone F w s := fun h' => ha.2 ⟨w, mem_erase.mpr ⟨hn,hw⟩, h'.1⟩
      rw [event, if_neg h0, mul_zero]
  · rw [sum_eq_zero]
    · exact Route.cycle_nonneg _ _
    · intro v hv
      have h0 : ¬ alone F v s := fun ha => h ⟨v,hv,ha⟩
      rw [event, if_neg h0, mul_zero]

theorem mean_sum (F : Finset V) (f : V → List V → ℝ) :
    mean I.p I.vertices (fun s => ∑ v ∈ F, f v s) =
    ∑ v ∈ F, mean I.p I.vertices (f v) := by
  induction F using Finset.induction_on with
  | empty => simp [mean_const]
  | @insert v F hv ih =>
    simp only [sum_insert hv]
    rw [mean_add, ih]

private theorem scale_sum (F : Finset V) (c : ℝ) (f : V → ℝ) :
    c * (∑ v ∈ F, f v) = ∑ v ∈ F, c * f v := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert v F hv ih => rw [sum_insert hv, sum_insert hv, mul_add, ih]

/-- Exact additive estimate for the sum of expected singleton trips. -/
theorem trip_sum (ho : o ∈ I.vertices) (hp : I.p o = 1)
    (hb : B I ≤ 1) (F : Finset V) (sub : ∀ v ∈ F, v ∈ I.vertices)
    (far : ∀ v ∈ F, 4 < radius I o v) :
    (∑ v ∈ F, radius I o v * I.p v) ≤ (4/3) * B I := by
  have hF := active_prob I o ho hp hb F sub far
  have h := mean_mono I I.vertices (charge I o ho F sub)
  rw [mean_sum I F (fun v s => radius I o v * event (alone F v) s), depot_mean I o ho hp] at h
  have h' : (3/4) * (∑ v ∈ F, radius I o v * I.p v) ≤ B I := by
    rw [scale_sum]
    refine le_trans (sum_le_sum ?_) h
    intro v hv
    rw [mean_scale, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (alone_prob I F hF (sub v hv)) (radius_nonneg I o v)
  linarith

theorem singleton (v : V) (hv : v ∈ I.vertices) :
    depotCost I o [v] = radius I o v * I.p v := by
  have h : (fun s => walk I.D o (onSample s [v]) o) =
      fun s => radius I o v * event (fun w => trial v w = true) s := by
    funext s
    by_cases hs : v ∈ s <;> simp [onSample, hs, walk, trial, event, radius, I.D.self]
  rw [depotCost, h, mean_scale]
  exact congrArg (fun x => radius I o v * x) (actual_p I hv)

theorem singleton_bound (l : List V) (nd : l.Nodup) (sub : l ⊆ I.vertices) :
    depotCost I o l ≤ ∑ v ∈ l.toFinset, radius I o v * I.p v := by
  induction l with
  | nil => simp [depotCost, onSample, walk, I.D.self, mean_const]
  | cons v l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    have hn' : v ∉ l.toFinset := by simpa using hn
    rw [List.toFinset_cons, sum_insert hn']
    refine le_trans (batches I o [v] l) ?_
    rw [singleton I o v (sub (by simp))]
    exact add_le_add le_rfl (ih ht (fun _ h => sub (List.mem_cons_of_mem v h)))

/-- This bound holds for any fixed permutation of any subset of the far
customers. Intermediate depot traversals are shortcut by batches. -/
theorem any_order (ho : o ∈ I.vertices) (hp : I.p o = 1) (hb : B I ≤ 1)
    (l : List V) (nd : l.Nodup) (sub : l ⊆ I.vertices)
    (far : ∀ v ∈ l, 4 < radius I o v) : depotCost I o l ≤ 4/3 := by
  have h := trip_sum I o ho hp hb l.toFinset
    (fun _ h => sub (List.mem_toFinset.mp h)) (fun _ h => far _ (List.mem_toFinset.mp h))
  exact (singleton_bound I o l nd sub).trans (h.trans (by linarith))

/-- Any reference sample obtained by restricting the original sample
and reinstating the depot keeps the full instance's normalization. -/
theorem reference (ho : o ∈ I.vertices) (hp : I.p o = 1) (l : List V) :
    mean I.p I.vertices (fun s => post I (o :: onSample s l)) ≤ B I := by
  rw [← depot_mean I o ho hp]
  apply mean_mono I
  intro s
  apply post_sub I
  intro v hv
  rcases List.mem_cons.mp hv with h | h
  · exact List.mem_cons.mpr (Or.inl h)
  · exact List.mem_cons_of_mem o (of_decide_eq_true (List.mem_filter.mp h).2)

/-- Remove the far customers. The two lists together with the depot
exhaust the support. The estimate permits arbitrary subsequent orders of
both lists, including orders obtained using an independent reference sample. -/
theorem removal (ho : o ∈ I.vertices) (hp : I.p o = 1) (hb : B I ≤ 1) :
    ∃ F R : List V, (o :: (F ++ R)).Perm I.vertices ∧
      (∀ v ∈ F, 4 < radius I o v) ∧
      (∀ v ∈ R, radius I o v ≤ 4) ∧
      (∀ v ∈ o :: R, ∀ w ∈ o :: R, I.D.d v w ≤ 8) ∧
      (∀ f : List V, f.Perm F → depotCost I o f ≤ 4/3) ∧
      (∀ r : List V, r.Perm R → P I ≤ 4/3 + depotCost I o r) := by
  let far := fun v => decide (4 < radius I o v)
  let F := (I.vertices.erase o).filter far
  let R := (I.vertices.erase o).filter (fun v => !far v)
  have hperm : (o :: (F ++ R)).Perm I.vertices :=
    ((List.filter_append_perm far (I.vertices.erase o)).cons o).trans
      (List.perm_cons_erase ho).symm
  have hf : ∀ v ∈ F, 4 < radius I o v :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have hr : ∀ v ∈ R, radius I o v ≤ 4 := by
    intro v h
    simpa [far] using (List.mem_filter.mp h).2
  have hr' : ∀ v ∈ o :: R, radius I o v ≤ 4 := by
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · subst v
      simp [radius, I.D.self]
    · exact hr _ h
  have hprice : ∀ f : List V, f.Perm F → depotCost I o f ≤ 4/3 := by
    intro f h
    have nd : F.Nodup := (I.nodup.erase o).filter far
    apply any_order I o ho hp hb f (h.nodup_iff.mpr nd)
    · intro v hv
      exact List.mem_of_mem_erase (List.mem_filter.mp (h.mem_iff.mp hv)).1
    · exact fun v hv => hf v (h.mem_iff.mp hv)
  refine ⟨F, R, hperm, hf, hr, fun v hv w hw => diameter I (hr' v hv) (hr' w hw),
    hprice, ?_⟩
  intro r h
  have hfull := ((((List.Perm.refl F).append h).cons o).trans hperm)
  exact (Budget.fixed_depot I o _ hp hfull).trans
    ((batches I o F r).trans (add_le_add (hprice _ (.refl _)) le_rfl))

end Gap.Far
