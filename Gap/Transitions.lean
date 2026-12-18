import Gap.RankGeometry
import Gap.Realize
import Gap.Service

/-!
# Realizing the integral routes of a stable ordinary class

The routes in the flow network only use tracks that visited this cell. We
extend the permutation by the identity on every skipped track. Truncating
the service lists allows any integral reward up to the optimum, without
changing the paths or charging any transit vertex as a service.
-/

noncomputable section
namespace Gap.Transitions
open Gap.RankGeometry Gap.Ranks Gap.Tracks
open scoped Classical

variable {I V : Type} {F : Family I V} {D : Directed V ℝ}
  {τ η : ℝ} {Z : ℕ → I → V}

/-- The full class includes the labels skipped in this cell. -/
abbrev Track (F : Family I V) := {i : I // F.member i}
abbrev pool (F : Family I V) := classUnion F.cells F.m F.j F.base
abbrev left (F : Family I V) (Z : ℕ → I → V) (i : Track F) := Z F.j i.val
abbrev right (F : Family I V) (Z : ℕ → I → V) (i : Track F) := Z (F.j + 1) i.val

def up (i : F.Label) : Track F := ⟨i.val, i.property.1⟩

theorem up_inj : Function.Injective (up (F := F)) :=
  fun _ _ h => Subtype.ext (congrArg (fun i : Track F => i.val) h)

theorem stay (reg : Region F.cells F.m Z D.d τ η) (jm : F.j < F.m)
    (i : Track F) : Segments.Cheap D η (left F Z i) ⟨right F Z i, []⟩ := by
  apply Segments.short_walk (reg.pos.trans reg.scale)
  have step : D.d (left F Z i) (right F Z i) ≤ τ + η :=
    reg.step_cost jm (Or.inl rfl)
  change D.d (left F Z i) (right F Z i) ≤ 4 * η
  linarith [reg.pos, reg.scale]

variable [Fintype I] [Fintype V]

/-- Reachability of all ordered pairs gives the boundary-to-boundary
cost estimate for every sublist, including the empty one. -/
theorem serve (reg : Region F.cells F.m Z D.d τ η) (jm : F.j < F.m)
    {i k : F.Label} {vs : List F.Customer}
    (path : (F.cell.a i :: (vs ++ [F.cell.b k])).Pairwise F.cell.R)
    (n : ℕ) :
    Segments.Cheap D η (left F Z (up i))
      ⟨right F Z (up k), (vs.map Subtype.val).take n⟩ := by
  apply Segments.ordinary (reg.pos.trans reg.scale) (F.c.first i.val) _
    ((reg.enter F.j jm i.val i.property.2).trans reg.scale)
  have hs : (F.cell.a i :: (vs ++ [F.cell.b k])).Pairwise
      (fun x y => D.d x.val y.val ≤ η) :=
    path.imp (fun {_ _} h => reg.ordinary F.j jm F.ordinary _ _ h)
  have hm := (List.pairwise_map (f := fun x : F.Customer => x.val)
    (R := fun x y => D.d x y ≤ η)).mpr hs
  simp only [List.map_cons, List.map_append, List.map_nil] at hm
  change (F.c.first i.val :: ((vs.map Subtype.val).take n ++ [Z (F.j+1) k.val])).Pairwise _
  rw [reg.leave F.j jm k.val k.property.2]
  exact hm.sublist (((List.take_sublist n _).append_right _).cons₂ _)

/-- Read the aligned list of sources, sinks and routes as functions. The
recursion chooses the first n rewarded occurrences across the routes.
Indices outside the source list use the identity with an empty list. -/
theorem choose_routes (reg : Region F.cells F.m Z D.d τ η) (jm : F.j < F.m)
    {s t : List F.Label} {W : List (List F.Customer)}
    (routes : F.cell.Connected F.cell.R s t W) (nd : (s.map up).Nodup)
    (n : ℕ) (hn : n ≤ W.flatten.length) :
    ∃ (p : Track F → Track F) (jobs : Track F → List V),
      (s.map up).map p = t.map up ∧
      (∀ i, i ∉ s.map up → p i = i ∧ jobs i = []) ∧
      (∀ i, F.c.allowed i.val (p i).val) ∧
      (∀ i, Segments.Cheap D η (left F Z i) ⟨right F Z (p i), jobs i⟩) ∧
      ((s.map up).flatMap jobs).Sublist (W.flatten.map Subtype.val) ∧
      ((s.map up).flatMap jobs).length = n := by
  induction routes generalizing n with
  | nil =>
    have eq : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact ⟨id, fun _ => [], rfl, fun _ _ => ⟨rfl, rfl⟩,
      fun _ => Or.inl rfl, stay reg jm, .refl _, rfl⟩
  | @cons i k s t W vs step _ ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.flatten_cons, List.length_append] at hn
    obtain ⟨p, f, map, off, allow, cheap, sub, len⟩ :=
      ih nd.2 (n - vs.length) (by omega)
    let p' := fun x => if x = up i then up k else p x
    let g := fun x => if x = up i then (vs.map Subtype.val).take n else f x
    have diff (x : Track F) (hx : x ∈ s.map up) : x ≠ up i := by
      intro e
      exact nd.1 (e ▸ hx)
    have mp : (s.map up).map p' = t.map up :=
      (List.map_inj_left.mpr fun x hx => show p' x = p x from if_neg (diff x hx)).trans map
    have fl : ((i :: s).map up).flatMap g =
        (vs.map Subtype.val).take n ++ (s.map up).flatMap f := by
      rw [List.map_cons, List.flatMap_cons, show g (up i) = _ from if_pos rfl]
      exact congrArg _ (List.flatMap_congr fun x hx =>
        show g x = f x from if_neg (diff x hx))
    refine ⟨p', g, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.map_cons, List.map_cons, mp]
      exact congrArg (fun x => x :: t.map up) (if_pos rfl)
    · intro x hx
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      simpa only [p', g, if_neg hx.1] using off x hx.2
    · intro x
      by_cases ex : x = up i
      · subst x
        rw [show p' (up i) = up k from if_pos rfl]
        exact .inr ⟨F.ordinary, i.property.2, k.property.2,
          (List.pairwise_cons.mp step).1 (F.cell.b k) (by simp)⟩
      · simpa only [p', if_neg ex] using allow x
    · intro x
      by_cases ex : x = up i
      · subst x
        simpa only [p', g, if_pos rfl] using serve reg jm step n
      · simpa only [p', g, if_neg ex] using cheap x
    · rw [fl, List.flatten_cons, List.map_append]
      exact (List.take_sublist n _).append sub
    · rw [fl, List.length_append, List.length_take, List.length_map, len]
      omega

section Lists
variable {K : Type} {indices : List K} {f : K → List V}

omit [Fintype V] in
/-- Disjointness in the flattened flow decomposition implies exclusive
assignment to the label-indexed lists. -/
theorem exclusive {P : V → Prop} (off : ∀ i, i ∉ indices → f i = [])
    (nd : (indices.flatMap f).Nodup) (inside : ∀ v ∈ indices.flatMap f, P v) :
    Realize.Assigned P f := by
  have active (i : K) (v : V) (h : v ∈ f i) : i ∈ indices := by
    by_contra ne
    rw [off i ne] at h
    simp at h
  obtain ⟨each, pair⟩ := List.nodup_flatMap.mp nd
  have all : ∀ i ∈ indices, ∀ j ∈ indices, i = j ∨ (f i).Disjoint (f j) := by
    have rel : indices.Pairwise (fun i j => i = j ∨ (f i).Disjoint (f j)) :=
      pair.imp (fun {_ _} h => Or.inr h)
    have sym : Symmetric (fun i j => i = j ∨ (f i).Disjoint (f j)) :=
      fun {_ _} h => h.imp Eq.symm List.Disjoint.symm
    exact fun _ hi _ hj => List.Pairwise.forall_of_forall sym
      (fun _ _ => Or.inl rfl) rel hi hj
  constructor
  · exact fun i v hv => inside v (List.mem_flatMap.mpr ⟨i, active i v hv, hv⟩)
  · intro i
    by_cases h : i ∈ indices
    · exact each i h
    · rw [off i h]; exact List.nodup_nil
  · intro i j v hi hj
    exact (all i (active i v hi) j (active j v hj)).resolve_right
      (fun dis => List.disjoint_left.mp dis hi hj)

omit [Fintype V] in
theorem full_weight [Fintype K] (nd : indices.Nodup)
    (off : ∀ i, i ∉ indices → f i = []) :
    (∑ i, ((f i).length : ℝ)) = ((indices.flatMap f).length : ℝ) := by
  have eq : (∑ i ∈ indices.toFinset, ((f i).length : ℝ)) =
      ∑ i, ((f i).length : ℝ) :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ ne =>
      by simp [off i (by simpa using ne)]
  rw [← eq, List.sum_toFinset _ nd]
  clear nd off eq
  induction indices with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, Nat.cast_add, ih]

end Lists

/-- A class value can be split at any requested integer. In particular this
applies to the value of any optimal flow returned by Family.integral_ranks.
Only feasibility of the comparison flow is needed. -/
theorem layer (reg : Region F.cells F.m Z D.d τ η) (jm : F.j < F.m)
    {f : Network.Flow F.Customer F.cell.Arc} (feas : F.cell.network.Feasible f)
    (n : ℕ) (hn : (n : ℤ) ≤ F.cell.network.dot f Network.weight) :
    ∃ (t : Reset.Step (Track F)) (jobs : Track F → List V),
      Realize.Layer D η (pool F) t (left F Z) (right F Z) jobs ∧
      (∀ i, F.c.allowed i.val (t.p i).val) ∧
      (∀ i, ¬ F.c.visits i.val → t.p i = i ∧ jobs i = []) ∧
      (∑ i, t.w i) = (n : ℝ) := by
  obtain ⟨g, _, _, u, W, opt, perm, _, _, nd, score, connected, _⟩ :=
    F.cell.integral_routes
  have bound : n ≤ (W.map Network.served).flatten.length :=
    Int.ofNat_le.mp (hn.trans ((opt.2 f feas).trans_eq score.symm))
  have labels := F.cell.labels.unique.map (up_inj (F := F))
  obtain ⟨p, jobs, mp, off, allow, cheap, sub, len⟩ :=
    choose_routes reg jm (connected _ (fun _ _ h => h)) labels n bound
  have surj : Function.Surjective p := by
    intro i
    by_cases hi : i ∈ F.cell.labels.items.map up
    · have mem := (perm.map up).mem_iff.mpr hi
      rw [← mp] at mem
      obtain ⟨j, _, e⟩ := List.mem_map.mp mem
      exact ⟨j, e⟩
    · exact ⟨i, (off i hi).1⟩
  let σ := Equiv.ofBijective p ((Fintype.bijective_iff_surjective_and_card p).mpr ⟨surj, rfl⟩)
  let t : Reset.Step (Track F) := ⟨σ, fun i => (jobs i).length, fun _ => Nat.cast_nonneg _⟩
  have zero : ∀ i, i ∉ F.cell.labels.items.map up → jobs i = [] := fun i h => (off i h).2
  have unique := sub.nodup (nd.map (Subtype.val_injective : Function.Injective
    (fun v : F.Customer => v.val)))
  have assigned : Realize.Assigned (pool F) jobs := by
    apply exclusive zero unique
    intro v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (sub.subset hv)
    exact x.property
  refine ⟨t, jobs, ⟨assigned, fun _ => rfl, stay reg jm, cheap⟩, allow, ?_, ?_⟩
  · intro i skip
    apply off i
    intro mem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
    exact skip x.property.2
  · exact (full_weight labels zero).trans (congrArg (fun k : ℕ => (k : ℝ)) len)

/-- Use an arbitrary fixed alphabet throughout a stable interval, even if
the currently visited labels vary from cell to cell. -/
theorem layer_on {K : Type} [Fintype K] (e : K ≃ Track F)
    (reg : Region F.cells F.m Z D.d τ η) (jm : F.j < F.m)
    {f : Network.Flow F.Customer F.cell.Arc} (feas : F.cell.network.Feasible f)
    (n : ℕ) (hn : (n : ℤ) ≤ F.cell.network.dot f Network.weight) :
    ∃ (t : Reset.Step K) (jobs : K → List V),
      Realize.Layer D η (pool F) t (left F Z ∘ e) (right F Z ∘ e) jobs ∧
      (∀ i, F.c.allowed (e i).val (e (t.p i)).val) ∧
      (∀ i, ¬ F.c.visits (e i).val → t.p i = i ∧ jobs i = []) ∧
      (∑ i, t.w i) = (n : ℝ) := by
  obtain ⟨t, jobs, layer, allow, skip, score⟩ := layer reg jm feas n hn
  let σ := (e.trans t.p).trans e.symm
  let u : Reset.Step K := ⟨σ, t.w ∘ e, fun i => t.nonneg (e i)⟩
  have eq (i : K) : e (u.p i) = t.p (e i) := e.apply_symm_apply _
  refine ⟨u, jobs ∘ e, ⟨?_, fun i => layer.weight (e i), fun i => layer.stay (e i), ?_⟩,
    ?_, ?_, ?_⟩
  · exact ⟨fun i => layer.assigned.inside (e i), fun i => layer.assigned.nodup (e i),
      fun i j v hi hj => e.injective (layer.assigned.unique _ _ v hi hj)⟩
  · intro i
    simpa only [Function.comp_apply, eq] using
      (show Segments.Cheap D η (left F Z (e i))
        ⟨right F Z (t.p (e i)), jobs (e i)⟩ from layer.serve (e i))
  · intro i
    rw [eq]
    exact allow _
  · intro i h
    obtain ⟨fix, empty⟩ := skip (e i) h
    exact ⟨e.injective ((eq i).trans fix), empty⟩
  · rw [← score]
    exact Finset.sum_bij (fun i _ => e i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.injective h)
      (fun x _ => ⟨e.symm x, Finset.mem_univ _, e.apply_symm_apply x⟩) (fun _ _ => rfl)

/-- Divide a target number of customers among a finite set of classes. -/
theorem allocate {C : Type} (s : Finset C) (cap : C → ℕ) (n : ℕ)
    (hn : n ≤ ∑ i ∈ s, cap i) :
    ∃ a : C → ℕ, (∀ i ∈ s, a i ≤ cap i) ∧ (∑ i ∈ s, a i) = n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.sum_empty] at hn
    exact ⟨fun _ => 0, by simp, by simp [Nat.eq_zero_of_le_zero hn]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hn
    obtain ⟨a, ha, eq⟩ := ih (n - cap i) (by omega)
    let b := fun j => if j = i then min n (cap i) else a j
    have keep (j : C) (hj : j ∈ s) : b j = a j := if_neg (by rintro rfl; contradiction)
    refine ⟨b, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [b]
      · rw [keep j hj]
        exact ha j hj
    · rw [Finset.sum_insert hi, Finset.sum_congr rfl keep, eq, show b i = min n (cap i) from if_pos rfl]
      omega

theorem nonnegative {f : Network.Flow F.Customer F.cell.Arc}
    (feas : F.cell.network.Feasible f) : 0 ≤ F.cell.network.dot f Network.weight := by
  rw [Network.score, ← total_zero F.cell.network.customers.items]
  exact total_le fun v _ => (feas.1 (.inl v)).1

/-- The rich-cell choice in Section 9. Given the small classes and a total
integral value at least n, the class layers select exactly n different
customers. Setting n to 10Ng also bounds every individual class's weight. -/
theorem rich_cell {C : Type} [Fintype C] (F : C → Family I V) (q : C → ℕ)
    (e : ∀ c, Fin (q c) ≃ Track (F c))
    (reg : ∀ c, Region (F c).cells (F c).m Z D.d τ η)
    (jm : ∀ c, (F c).j < (F c).m)
    (disjoint : ∀ c d v, pool (F c) v → pool (F d) v → c = d)
    {f : ∀ c, Network.Flow (F c).Customer (F c).cell.Arc}
    (feas : ∀ c, (F c).cell.network.Feasible (f c))
    (n : ℕ) (hn : (n : ℤ) ≤ ∑ c, (F c).cell.network.dot (f c) Network.weight) :
    ∃ (t : ∀ c, Reset.Step (Fin (q c))) (jobs : ∀ c, Fin (q c) → List V),
      (∀ c, Realize.Layer D η (pool (F c)) (t c)
        (left (F c) Z ∘ e c) (right (F c) Z ∘ e c) (jobs c)) ∧
      Realize.Assigned (fun v => ∃ c, pool (F c) v)
        (fun i : Realize.Piece q => jobs i.1 i.2) ∧
      (∀ c, (∑ i, (t c).w i) ≤ (n : ℝ)) ∧
      (∑ c, ∑ i, (t c).w i) = (n : ℝ) := by
  let cap := fun c => ((F c).cell.network.dot (f c) Network.weight).toNat
  have eq (c : C) : (cap c : ℤ) = (F c).cell.network.dot (f c) Network.weight :=
    Int.toNat_of_nonneg (nonnegative (feas c))
  have room : n ≤ ∑ c, cap c := by
    apply Int.ofNat_le.mp
    rw [Nat.cast_sum]
    simpa only [eq] using hn
  obtain ⟨a, low, sum⟩ := allocate Finset.univ cap n room
  have bound (c : C) : (a c : ℤ) ≤ (F c).cell.network.dot (f c) Network.weight :=
    (Int.ofNat_le.mpr (low c (Finset.mem_univ _))).trans_eq (eq c)
  have each := fun c => layer_on (e c) (reg c) (jm c) (feas c) (a c) (bound c)
  let t := fun c => Classical.choose (each c)
  let jobs := fun c => Classical.choose (Classical.choose_spec (each c))
  have spec := fun c => Classical.choose_spec (Classical.choose_spec (each c))
  have good : ∀ c, Realize.Layer D η (pool (F c)) (t c)
        (left (F c) Z ∘ e c) (right (F c) Z ∘ e c) (jobs c) := fun c => (spec c).1
  have weight (c : C) : (∑ i, (t c).w i) = (a c : ℝ) := (spec c).2.2.2
  refine ⟨t, jobs, good, ?_, ?_, ?_⟩
  · refine ⟨fun i v h => ⟨i.1, (good i.1).assigned.inside i.2 v h⟩,
      fun i => (good i.1).assigned.nodup i.2, ?_⟩
    rintro ⟨c,i⟩ ⟨d,j⟩ v hi hj
    have ecd := disjoint c d v ((good c).assigned.inside i v hi)
      ((good d).assigned.inside j v hj)
    subst d
    have eij := (good c).assigned.unique i j v hi hj
    rw [eij]
  · intro c
    rw [weight, ← sum]
    exact Nat.cast_le.mpr (Finset.single_le_sum (fun i _ => Nat.zero_le (a i))
      (Finset.mem_univ c))
  · rw [Finset.sum_congr rfl (fun c _ => weight c), ← Nat.cast_sum, sum]

end Gap.Transitions
