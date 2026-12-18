import Gap.HeavyBlocks
import Gap.Board

/-!
# Bounding visits on large classes by the short-return alternative

Keep a segment for every (track, region, cell) position in the board,
using empty segments at the unmarked positions. This preserves the tour
order and a direct bound on the remainders when cutting windows.
-/

noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows Gap.Target.Input
open scoped Classical

variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k t : ℝ}
  {g N B r : ℕ} {b : ℕ → ℕ} {c : Cells I s b N} {rs : List (List ℕ)}
  {X : GridData s r B}

namespace LargeVisits

def part (X : GridData s r B) (mark : Fin B → ℕ → Fin r → Prop)
    (i : Fin r) (a : Fin B) (j : ℕ) : List ℕ :=
  if mark a j i then (X i a j).map Subtype.val else []

def segments (N : ℕ) (X : GridData s r B) (mark : Fin B → ℕ → Fin r → Prop) :=
  (List.finRange r).flatMap fun i =>
    (List.finRange B).flatMap fun a =>
      (List.range N).map (part X mark i a)

private theorem flat_sub {α β : Type} {f g : α → List β}
    (l : List α) (h : ∀ i, (f i).Sublist (g i)) :
    (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact .slnil
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h i).append ih

theorem flat (N : ℕ) (X : GridData s r B) (mark : Fin B → ℕ → Fin r → Prop) :
    (segments N X mark).flatten =
      (List.finRange r).flatMap fun i => (List.finRange B).flatMap fun a =>
        (List.range N).flatMap (part X mark i a) := by
  simp only [segments, ← List.flatMap_id, List.flatMap_assoc, List.flatMap_map, id]

theorem follows (N : ℕ) (X : GridData s r B) (mark : Fin B → ℕ → Fin r → Prop) :
    (segments N X mark).flatten.Sublist ((rows N X).map Subtype.val) := by
  rw [flat]
  simp only [rows, row, List.map_flatMap]
  apply flat_sub
  intro i
  apply flat_sub
  intro a
  apply flat_sub
  intro j
  unfold part
  split
  · exact .refl _
  · exact List.nil_sublist _

private theorem fin_length {α : Type} {m : ℕ} (f : Fin m → List α) :
    ((List.finRange m).flatMap f).length = ∑ i, (f i).length := by
  rw [List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]

private theorem range_length {α : Type} (m : ℕ) (f : ℕ → List α) :
    ((List.range m).flatMap f).length = ∑ i ∈ Finset.range m, (f i).length := by
  have h : (List.range m).toFinset = Finset.range m := by ext; simp
  rw [List.length_flatMap, ← List.sum_toFinset _ List.nodup_range, h]

theorem pieces (N : ℕ) (X : GridData s r B) (mark : Fin B → ℕ → Fin r → Prop) :
    (segments N X mark).length = r * (B * N) := by
  simp only [segments, fin_length, List.length_map, List.length_range,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem total (N : ℕ) (X : GridData s r B) (mark : Fin B → ℕ → Fin r → Prop) :
    ((segments N X mark).flatten.length : ℝ) =
      ∑ a, ∑ j ∈ Finset.range N, ∑ i,
        if mark a j i then ((X i a j).length : ℝ) else 0 := by
  rw [flat]
  simp only [fin_length, range_length, Nat.cast_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : mark a j i <;> simp [part, h]

theorem returns (mark : Fin B → ℕ → Fin r → Prop)
    (back : ∀ a j, j < N → ∀ i, mark a j i →
      ∀ x ∈ X i a j, ∀ y ∈ X i a j, I.D.d y.val x.val ≤ 2 * diameter L g) :
    ∀ l ∈ segments N X mark, ∀ x ∈ l, ∀ y ∈ l, I.D.d y x ≤ 2 * diameter L g := by
  intro l hl
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hl
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  by_cases h : mark a j i
  · rw [part, if_pos h]
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact back a j (List.mem_range.mp hj) i h u hu v hv
  · simp [part, h]

theorem few_pieces (h : Input I o s T L k g)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t)
    (board : Board c w rs X) (mark : Fin B → ℕ → Fin r → Prop) :
    ((segments N X mark).length : ℝ) * N ≤ 2*(L^6)*mass I.p s := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := sc.large; omega)
  have hb := (le_div_iff₀ hp).mp board.bound
  have hr : (r : ℝ) ≤ L^6 := by
    rw [h.log]
    exact_mod_cast board.lim
  rw [pieces, Nat.cast_mul, Nat.cast_mul, mul_assoc]
  calc
    _ ≤ (r:ℝ) * (2*mass I.p s) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ ≤ L^6 * (2*mass I.p s) :=
      mul_le_mul_of_nonneg_right hr (mul_nonneg (by norm_num) (mass_nonneg I.pos _))
    _ = _ := by ring

end LargeVisits

/-- If the short-return event fails, at most M/12 visits can lie in
marked track portions admitting the indicated pairwise returns. In
particular one may mark all large classes of stable cells. -/
theorem few_large (h : Input I o s T L k g)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t)
    (ok : Good h c t w) (runs : Runs c o w (mass I.p s) rs)
    (board : Board c w rs X) (no : ¬ WindowEvent I o s t (diameter L g) w)
    (mark : Fin B → ℕ → Fin r → Prop)
    (back : ∀ a j, j < N → ∀ i, mark a j i →
      ∀ x ∈ X i a j, ∀ y ∈ X i a j, I.D.d y.val x.val ≤ 2 * diameter L g) :
    (∑ a, ∑ j ∈ Finset.range N, ∑ i,
      if mark a j i then ((X i a j).length : ℝ) else 0) ≤ mass I.p s / 12 := by
  rw [← LargeVisits.total]
  apply le_of_not_gt
  intro many
  apply no
  have sub := LargeVisits.follows N X mark
  rw [board.flat, runs.covers] at sub
  have hs := segment_slack sc (by linarith [h.growth]) (LargeVisits.few_pieces h sc board mark)
  exact event_of_segments h ok.regular sc.pos (sub.trans List.filter_sublist)
    many.le hs (LargeVisits.returns mark back)

end Gap.Target
