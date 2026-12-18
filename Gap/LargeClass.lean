import Gap.Action
import Gap.CutScale

/-!
# Returning through a large class

Filter the endpoint list of the reference tour to the class in question.
Shortcutting never increases its length. If every gap cost at least the
diameter, the number of gaps would then contradict the four-unit budget.
The two labels of a short gap supply an allowed suffix and prefix.
-/

namespace Gap.Target

open Gap.Model Gap.Windows Gap.Target.Input
open scoped Classical

private theorem separated {ι V : Type} (D : Directed V ℝ) (a z : ι → V)
    (o : V) (R : ℝ) (h : ι) (l : List ι)
    (far : ∀ u ∈ h :: l, ∀ v ∈ h :: l, R ≤ D.d (z u) (a v)) :
    (l.length : ℝ) * R ≤ walk D (z h) (l.flatMap fun i => [a i, z i]) o := by
  induction l generalizing h with
  | nil => simpa [walk] using D.pos (z h) o
  | cons i l ih =>
    have bound := ih i (fun u hu v hv =>
      far u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
    have jump := far h (by simp) i (by simp)
    rw [List.length_cons, Nat.cast_succ, List.flatMap_cons, List.cons_append,
      List.cons_append, List.nil_append, walk, walk]
    linarith only [bound, jump, D.pos (a i) (z i)]

private theorem endpoint_gap {ι V : Type} (D : Directed V ℝ) (a z : ι → V)
    (o : V) (R : ℝ) (l : List ι) (pos : 0 < R)
    (large : 1 + 4/R < (l.length : ℝ))
    (budget : walk D o (l.flatMap fun i => [a i, z i]) o ≤ 4) :
    ∃ u ∈ l, ∃ v ∈ l, D.d (z u) (a v) < R := by
  by_contra none
  have far (u : ι) (hu : u ∈ l) (v : ι) (hv : v ∈ l) : R ≤ D.d (z u) (a v) :=
    le_of_not_gt (fun lt => none ⟨u, hu, v, hv, lt⟩)
  have size : 4 < ((l.length : ℝ) - 1) * R :=
    (div_lt_iff₀ pos).mp (by linarith only [large])
  cases l with
  | nil =>
    rw [List.length_nil, Nat.cast_zero] at size
    linarith only [size, pos]
  | cons h l =>
    rw [List.length_cons, Nat.cast_succ] at size
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
      walk, walk] at budget
    have bound := separated D a z o R h l far
    linarith only [size, budget, bound, D.pos o (a h), D.pos (a h) (z h)]

private theorem filtered_gap {ι V : Type} [Fintype ι] (D : Directed V ℝ) (a z : ι → V)
    (o : V) (R : ℝ) (p : ι → Prop) (pos : 0 < R)
    (large : 1 + 4/R < (Fintype.card {i : ι // p i} : ℝ))
    (embed : ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧
      walk D o (l.flatMap fun i => [a i, z i]) o ≤ 4) :
    ∃ u, p u ∧ ∃ v, p v ∧ D.d (z u) (a v) < R := by
  obtain ⟨l, nd, all, cost⟩ := embed
  let group := l.filter (fun i => decide (p i))
  have mem (i : ι) : i ∈ group ↔ p i := by simp [group, all i]
  have eq : group.toFinset = Finset.univ.filter p := by
    ext i
    simp [mem i]
  have nd' : group.Nodup := nd.filter _
  rw [Fintype.card_subtype, ← eq, List.toFinset_card_of_nodup nd'] at large
  have sub : group.Sublist l := List.filter_sublist
  have trimmed := Route.shortcut D (sub.flatMap (fun i => [a i, z i])) o o
  obtain ⟨u, hu, v, hv, gap⟩ := endpoint_gap D a z o R group pos large (trimmed.trans cost)
  exact ⟨u, (mem u).mp hu, v, (mem v).mp hv, gap⟩

variable {I : Instance ℕ} {o : ℕ} {s : List ℕ} {r N g : ℕ} {L k t : ℝ}
  {X : Fin r → ℕ → List (Customer s)} {H : ℕ → Customer s → Prop}
  {filler : Fin r → Customer s}

/-- Large-class case of Lemma 6.3. The chronological endpoint walk supplies
the entire gap budget, including both depot connections. -/
theorem large_class_return (A : TrackRegion (subD I s) t N g X H filler)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t)
    (positive : 0 < diameter L g)
    (embed : ∃ l : List (Fin r), l.Nodup ∧ (∀ i, i ∈ l) ∧
      walk I.D o (l.flatMap fun i => [(A.Z 0 i).val, (A.Z N i).val]) o ≤ 4)
    {j : ℕ} (hj : j < N) (stable : Tracks.Stable (Tracks.steps A.cells) N j)
    {i : Fin r} (large : Large A (diameter L g) j i) :
    ∀ x ∈ X i j, ∀ y ∈ X i j, (subD I s).d y x ≤ 2 * diameter L g := by
  obtain ⟨u, hu, v, hv, gap⟩ := filtered_gap I.D (fun i => (A.Z 0 i).val)
    (fun i => (A.Z N i).val) o (diameter L g) (cls A j i) positive large embed
  change (subD I s).d (A.Z N u) (A.Z 0 v) < diameter L g at gap
  have suffix : Tracks.H (Tracks.steps A.cells) N (j+1) i u := by
    rw [← (stable i).2, hu.2]
    exact Tracks.H_self (Tracks.steps_id A.cells) hj.le _
  have front : Tracks.F (Tracks.steps A.cells) j i v := by
    rw [hv.1]
    exact Tracks.F_self (Tracks.steps_id A.cells) _ _
  have suffixCost := A.reg.path_le suffix le_rfl le_rfl
  have prefixCost := A.reg.path_le front hj.le le_rfl
  intro x hx y hy
  have visit := (A.visits j hj i).mpr (List.ne_nil_of_mem hx)
  have px := A.enter j hj i x hx
  have py := A.leave j hj i y hy
  rw [← A.reg.leave j hj i visit] at py
  have join₁ := (subD I s).tri y (A.Z (j+1) i) x
  have join₂ := (subD I s).tri (A.Z (j+1) i) (A.Z N u) x
  have join₃ := (subD I s).tri (A.Z N u) (A.Z 0 v) x
  have join₄ := (subD I s).tri (A.Z 0 v) (A.Z j i) x
  linarith only [px, py, join₁, join₂, join₃, join₄, prefixCost, suffixCost, gap, sc.back]

end Gap.Target
