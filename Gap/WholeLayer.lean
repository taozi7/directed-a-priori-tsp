import Gap.Transitions
import Gap.RankBins

/-!
# One complete layer in an ordinary stable cell

Allocate an integral target among the selected classes, run the labelled
flow construction in each of them and extend the resulting permutations
to the entire region alphabet. Unselected labels use the identity. The
service lists on different classes are disjoint by stability.
-/

noncomputable section
namespace Gap.WholeLayer
open Gap.RankGeometry Gap.Tracks Gap.Transitions Gap.Ranks
open scoped Classical
variable {I V A : Type} [Fintype I]

/-- Extend a collection of disjoint indexed jobs and a surjection on the
indices through an injection into the ambient labels. Both the assigned
customers and the exact total reward are preserved. -/
theorem extend (D : Directed V ℝ) {η : ℝ} {left right : I → V} {P : V → Prop}
    (indices : Finset A) (full : ∀ a, a ∈ indices)
    (e : A → I) (inj : Function.Injective e)
    (σ : A → A) (surj : Function.Surjective σ)
    (g : A → List V) (ha : Realize.Assigned P g)
    (stay : ∀ i, Segments.Cheap D η (left i) ⟨right i, []⟩)
    (serve : ∀ a, Segments.Cheap D η (left (e a)) ⟨right (e (σ a)), g a⟩) :
    ∃ (t : Reset.Step I) (jobs : I → List V),
      Realize.Layer D η P t left right jobs ∧
      (∑ i, t.w i) = ∑ a ∈ indices, ((g a).length : ℝ) ∧
      (∀ a, t.p (e a) = e (σ a)) ∧
      (∀ i, (∀ a, e a ≠ i) → t.p i = i ∧ jobs i = []) := by
  let active (i : I) := ∃ a, e a = i
  let p (i : I) := if h : active i then e (σ (Classical.choose h)) else i
  let jobs (i : I) := if h : active i then g (Classical.choose h) else []
  have on (a : A) : p (e a) = e (σ a) ∧ jobs (e a) = g a := by
    have ha : active (e a) := ⟨a, rfl⟩
    have he : Classical.choose ha = a := inj (Classical.choose_spec ha)
    simp only [p, jobs, dif_pos ha, he]
    exact ⟨trivial, trivial⟩
  have off (i : I) (hi : ¬active i) : p i = i ∧ jobs i = [] :=
    ⟨dif_neg hi, dif_neg hi⟩
  have onto : Function.Surjective p := by
    intro i
    by_cases h : active i
    · obtain ⟨a, rfl⟩ := h
      obtain ⟨b, rfl⟩ := surj a
      exact ⟨e b, (on b).1⟩
    · exact ⟨i, (off i h).1⟩
  let π := Equiv.ofBijective p
    ((Fintype.bijective_iff_surjective_and_card p).mpr ⟨onto, rfl⟩)
  let t : Reset.Step I := ⟨π, fun i => (jobs i).length, fun _ => Nat.cast_nonneg _⟩
  have origin {i : I} {v : V} (hv : v ∈ jobs i) : ∃ a, e a = i ∧ v ∈ g a := by
    by_cases hi : active i
    · obtain ⟨a, rfl⟩ := hi
      rw [(on a).2] at hv
      exact ⟨a, rfl, hv⟩
    · rw [(off i hi).2] at hv
      contradiction
  have assigned : Realize.Assigned P jobs := by
    constructor
    · intro i v hv
      obtain ⟨a, _, h⟩ := origin hv
      exact ha.inside a v h
    · intro i
      by_cases hi : active i
      · obtain ⟨a, rfl⟩ := hi
        rw [(on a).2]
        exact ha.nodup _
      · rw [(off i hi).2]
        exact List.nodup_nil
    · intro i j v hv hw
      obtain ⟨a, rfl, h1⟩ := origin hv
      obtain ⟨b, rfl, h2⟩ := origin hw
      exact congrArg e (ha.unique a b v h1 h2)
  refine ⟨t, jobs, ⟨assigned, fun _ => rfl, stay, ?_⟩, ?_, fun a => (on a).1,
    fun i hi => off i (fun ⟨a, he⟩ => hi a he)⟩
  · intro i
    change Segments.Cheap D η (left i) ⟨right (p i), jobs i⟩
    by_cases hi : active i
    · obtain ⟨a, rfl⟩ := hi
      rw [(on a).1, (on a).2]
      exact serve a
    · rw [(off i hi).1, (off i hi).2]
      exact stay i
  · have zero : (∑ i : I with active i, t.w i) = ∑ i, t.w i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hn
      have hz := (off i (fun h => hn (Finset.mem_filter.mpr ⟨hi, h⟩))).2
      change ((jobs i).length : ℝ) = 0
      simp [hz]
    rw [← zero]
    symm
    apply Finset.sum_bij (fun a _ => e a)
    · exact fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl⟩
    · exact fun _ _ _ _ he => inj he
    · intro i hi
      obtain ⟨a, he⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨a, full a, he⟩
    · intro a _
      change ((g a).length : ℝ) = ((jobs (e a)).length : ℝ)
      rw [(on a).2]

variable [Fintype V]

/-- The real-valued optimum used by the occupancy argument is an integer. -/
def capacity (F : Family I V) : ℕ :=
  (F.cell.network.dot (Classical.choose F.cell.network.optimal_exists)
    Network.weight).toNat

theorem capacity_eq (F : Family I V) : (capacity F : ℝ) = F.value := by
  have opt := Classical.choose_spec F.cell.network.optimal_exists
  rw [F.value_eq opt, ← Int.cast_natCast (R := ℝ)]
  exact congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg (nonnegative opt.1))

theorem single (F : Family I V) (D : Directed V ℝ) (Z : ℕ → I → V)
    {τ η : ℝ} (reg : Region F.cells F.m Z D.d τ η) (jm : F.j < F.m)
    (n : ℕ) (hn : n ≤ capacity F) :
    ∃ (t : Reset.Step (Track F)) (jobs : Track F → List V),
      Realize.Layer D η (pool F) t (left F Z) (right F Z) jobs ∧
      (∑ i, t.w i) = (n : ℝ) := by
  have opt := Classical.choose_spec F.cell.network.optimal_exists
  have room := (Int.ofNat_le.mpr hn).trans_eq
    (Int.toNat_of_nonneg (nonnegative opt.1))
  obtain ⟨t, jobs, h, _, _, he⟩ := Transitions.layer reg jm opt.1 n room
  exact ⟨t, jobs, h, he⟩

/-- All selected classes are executed in parallel. The total reward is
exactly the requested number. Every large class and every omitted class
is fixed, whether or not the representative list is exhaustive. -/
theorem layer (F : Family I V) (D : Directed V ℝ) (Z : ℕ → I → V)
    {τ η D₀ : ℝ} (reg : Region F.cells F.m Z D.d τ η) (jm : F.j < F.m)
    (S : Finset I)
    (distinct : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬Same (steps F.cells) F.m F.j i j)
    (small : ∀ i ∈ S, (Fintype.card {j : I // (F.rebase i).member j} : ℝ) ≤ 1 + 4 / D₀)
    (n : ℕ) (hn : (n : ℝ) ≤ ∑ i ∈ S, (F.rebase i).value) :
    ∃ (t : Reset.Step I) (jobs : I → List V),
      Realize.Layer D η F.c.member t (Z F.j) (Z (F.j + 1)) jobs ∧
      (∑ i, t.w i) = (n : ℝ) ∧
      (∀ i, Same (steps F.cells) F.m F.j i (t.p i)) ∧
      (∀ i, 1 + 4 / D₀ < (Fintype.card {k : I // Same (steps F.cells) F.m F.j i k} : ℝ) →
        t.p i = i) := by
  let B (c : ↥S) := F.rebase c.val
  have room : n ≤ ∑ c : ↥S, capacity (B c) := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum]
    simp only [capacity_eq]
    exact hn.trans_eq (Finset.sum_coe_sort S (fun i => (F.rebase i).value)).symm
  obtain ⟨a, low, sum⟩ := allocate Finset.univ (fun c => capacity (B c)) n room
  have each := fun c => single (B c) D Z reg jm (a c) (low c (Finset.mem_univ _))
  let t (c : ↥S) := Classical.choose (each c)
  let jobs (c : ↥S) := Classical.choose (Classical.choose_spec (each c))
  have spec := fun c => Classical.choose_spec (Classical.choose_spec (each c))
  have good (c : ↥S) : Realize.Layer D η (pool (B c)) (t c)
      (left (B c) Z) (right (B c) Z) (jobs c) := (spec c).1
  have weight (c : ↥S) : (∑ i, (t c).w i) = (a c : ℝ) := (spec c).2
  let K := Σ c : ↥S, Track (B c)
  let all : Finset K := Finset.univ.sigma (fun c => (Finset.univ : Finset (Track (B c))))
  have full (b : K) : b ∈ all := Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  let e (b : K) : I := b.2.val
  let σ (b : K) : K := ⟨b.1, (t b.1).p b.2⟩
  let g (b : K) : List V := jobs b.1 b.2
  have rel := Same.equivalence (steps F.cells) F.m F.j
  have inj : Function.Injective e := by
    rintro ⟨c,i⟩ ⟨d,j⟩ he
    change i.val = j.val at he
    have hcd : c = d := by
      apply Subtype.ext
      by_contra ne
      apply distinct c.val c.property d.val d.property ne
      have hi : Same (steps F.cells) F.m F.j c.val i.val := i.property
      rw [he] at hi
      exact rel.trans hi (rel.symm j.property)
    subst d
    rw [show i = j from Subtype.ext he]
  have surj : Function.Surjective σ := by
    rintro ⟨c,i⟩
    exact ⟨⟨c, (t c).p.symm i⟩, by simp [σ]⟩
  have inside (c : ↥S) (i : Track (B c)) (v : V) (hv : v ∈ jobs c i) :
      classUnion F.cells F.m F.j c.val v := (good c).assigned.inside i v hv
  have assigned : Realize.Assigned F.c.member g := by
    constructor
    · rintro ⟨c,i⟩ v hv
      obtain ⟨j, _, hj⟩ := inside c i v hv
      exact hj.2.1
    · exact fun b => (good b.1).assigned.nodup b.2
    · rintro ⟨c,i⟩ ⟨d,j⟩ v hi hj
      have hcd : c = d := by
        apply Subtype.ext
        by_contra ne
        exact disjoint_class_unions F.stable F.ordinary
          (distinct c.val c.property d.val d.property ne) (inside c i v hi) (inside d j v hj)
      subst d
      rw [(good c).assigned.unique i j v hi hj]
  have total : (∑ b ∈ all, ((g b).length : ℝ)) = (n : ℝ) := by
    unfold all
    rw [Finset.sum_sigma, ← sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [← weight c]
    exact Finset.sum_congr rfl (fun i _ => ((good c).weight i).symm)
  have stayAll (i : I) : Segments.Cheap D η (Z F.j i) ⟨Z (F.j + 1) i, []⟩ := by
    apply Segments.short_walk (reg.pos.trans reg.scale)
    have h : D.d (Z F.j i) (Z (F.j + 1) i) ≤ τ + η := reg.step_cost jm (Or.inl rfl)
    change D.d (Z F.j i) (Z (F.j + 1) i) ≤ 4 * η
    linarith [reg.scale, reg.pos]
  obtain ⟨u, w, layer, wt, along, outside⟩ := extend D all full e inj σ surj g
    assigned stayAll (fun b => (good b.1).serve b.2)
  refine ⟨u, w, layer, wt.trans total, ?_, ?_⟩
  · intro i
    by_cases hi : ∃ b, e b = i
    · obtain ⟨b, rfl⟩ := hi
      rw [along]
      exact rel.trans (rel.symm b.2.property) ((t b.1).p b.2).property
    · rw [(outside i (fun b he => hi ⟨b, he⟩)).1]
      exact rel.refl _
  · intro i large
    apply (outside i _).1
    rintro ⟨c,x⟩ rfl
    have hle : Fintype.card {y : I // Same (steps F.cells) F.m F.j x.val y} ≤
        Fintype.card (Track (B c)) := by
      apply Fintype.card_le_of_injective
        (fun y => (⟨y.val, rel.trans x.property y.property⟩ : Track (B c)))
      intro y z h
      exact Subtype.ext (congrArg (fun v : Track (B c) => v.val) h)
    exact (not_lt_of_ge ((Nat.cast_le.mpr hle).trans (small c.val c.property))) large

end Gap.WholeLayer
