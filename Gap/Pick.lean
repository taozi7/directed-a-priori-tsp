import Gap.LocalCase
import Gap.Loss

/-!
# Selecting the productive cells of a region

A flagged visit lies on a large class in a stable cell. Every other
visit belongs to a change cell, is charged to the N/100 bound for its
cell, or belongs to a stable cell with a feasible active layer.
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows Gap.Target.Input
open scoped Classical

/-- The visits on these labels can be used for the short-return argument. -/
def flagged {V : Type} {D : Directed V ℝ} {τ : ℝ} {N g r : ℕ}
    {Y : Fin r → ℕ → List V} {H : ℕ → V → Prop} {filler : Fin r → V}
    (A : TrackRegion D τ N g Y H filler) (R : ℝ) (j : ℕ) (i : Fin r) : Prop :=
  Tracks.Stable (Tracks.steps A.cells) N j ∧ Large A R j i

variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k t : ℝ} {g N r B : ℕ}
  {b : ℕ → ℕ} {c : Cells I s b N} {rs : List (List ℕ)} {X : GridData s r B}

private theorem sub_flat {α V : Type} {f g : α → List V} (l : List α)
    (sub : ∀ x, (f x).Sublist (g x)) : (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact .slnil
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (sub x).append ih

/-- Selecting the same cell in each run preserves the order of its
visits in the flattened board. -/
theorem cell_sublist (N : ℕ) (X : GridData s r B) (a : Fin B) {j : ℕ} (hj : j < N) :
    ((List.finRange r).flatMap fun i => X i a j).Sublist (rows N X) := by
  apply sub_flat
  intro i
  have h₁ : (X i a j).Sublist (row N X i a) := by
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      (List.singleton_sublist.mpr (List.mem_range.mpr hj)).flatMap (X i a)
  have h₂ : (row N X i a).Sublist ((List.finRange B).flatMap (row N X i)) := by
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
      (List.singleton_sublist.mpr (List.mem_finRange a)).flatMap (row N X i)
  exact h₁.trans h₂

theorem Board.cell_nodup (board : Board c w rs X)
    (runs : Runs c o w (mass I.p s) rs) (a : Fin B) {j : ℕ} (hj : j < N) :
    ((List.finRange r).flatMap fun i => X i a j).Nodup := by
  have nd : (rows N X).Nodup :=
    List.Nodup.of_map Subtype.val (by rw [board.flat]; exact runs.nd)
  exact nd.sublist (cell_sublist N X a hj)

/-- All selected indices are stable and admit the full reward. The count
bounds the visits in the other cells without choosing a class or a
customer before sampling. -/
theorem pick_layers (h : Input I o s T L k g) (ok : Good h c t w)
    (runs : Runs c o w (mass I.p s) rs) (board : Board c w rs X)
    (a : Fin B) (f : Fin r → Customer s)
    (A : TrackRegion (subD I s) t N g (fun i => X i a)
      (fun j v => v.val ∈ c.cell (a.val*N+j)) f) :
    ∃ pick : Finset ℕ, pick ⊆ Finset.range N ∧
      (∀ j ∈ pick, Tracks.Stable (Tracks.steps A.cells) N j) ∧
      (∀ j ∈ pick, ActiveLayer A (diameter L g) j) ∧
      (nVisits N X a:ℝ) ≤ (2*(L^6)^2)*(4*N) + (N:ℝ)^2/100 +
        (∑ j ∈ Finset.range N, ∑ i, if flagged A (diameter L g) j i
          then ((X i a j).length:ℝ) else 0) + (pick.card:ℝ)*(4*N) := by
  let stable := Tracks.Stable (Tracks.steps A.cells) N
  let ready := fun j => stable j ∧ ActiveLayer A (diameter L g) j
  let pick := (Finset.range N).filter ready
  let visits (j : ℕ) := ((∑ i, (X i a j).length : ℕ):ℝ)
  let big (j : ℕ) := ∑ i, if flagged A (diameter L g) j i
      then ((X i a j).length:ℝ) else 0
  refine ⟨pick, Finset.filter_subset _ _, fun j hj => (Finset.mem_filter.mp hj).2.1,
    fun j hj => (Finset.mem_filter.mp hj).2.2, ?_⟩
  have each (j : ℕ) (hj : j ∈ Finset.range N) :
      visits j ≤ (if ¬stable j then 4*(N:ℝ) else 0) + (N:ℝ)/100 + big j +
        (if ready j then 4*(N:ℝ) else 0) := by
    have ht := Finset.mem_range.mp hj
    have cap : visits j ≤ 4*(N:ℝ) := by
      unfold visits
      exact_mod_cast board.cap a j ht
    have hb : 0 ≤ big j := by
      apply Finset.sum_nonneg
      intro i _
      split <;> simp
    have hn := Nat.cast_nonneg (α := ℝ) N
    by_cases st : stable j
    case neg =>
      rw [if_pos st, if_neg (show ¬ready j from fun p => st p.1)]
      linarith only [cap, hb, hn]
    rw [if_neg (not_not.mpr st)]
    rcases local_case h ok board.nr board.lim A j ht st (a.val*N+j)
      (fun _ => Iff.rfl) (board.cover a j ht) (board.cell_nodup runs a ht) with ha | hc
    · rw [if_pos (show ready j from ⟨st,ha⟩)]
      linarith only [cap, hb, hn]
    · have he : (largeCount A (diameter L g) j : ℝ) = big j := by
        have hs : Tracks.Stable (Tracks.steps A.cells) N j := st
        simp [largeCount, big, flagged, hs, Nat.cast_sum]
      have hc' : visits j ≤ ((N/100:ℕ):ℝ) + big j := by
        rw [← he, ← Nat.cast_add]
        exact Nat.cast_le.mpr hc
      have hdiv : ((N/100:ℕ):ℝ) ≤ (N:ℝ)/100 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100)]
        exact_mod_cast Nat.div_mul_le_self N 100
      split <;> linarith only [hc', hdiv, hn]
  have changes : (∑ j ∈ Finset.range N, if ¬stable j then 4*(N:ℝ) else 0) ≤
      (2*(L^6)^2)*(4*N) := by
    have hcount := Tracks.changes_le (Tracks.steps_id A.cells) N (labels I)
      (by simpa using board.lim)
    have hbound : ((Tracks.changes (Tracks.steps A.cells) N N).card:ℝ) ≤ 2*(L^6)^2 := by
      rw [h.log]
      unfold labels logN at hcount
      exact_mod_cast hcount
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hbound (by positivity)
  have paid : (∑ j ∈ Finset.range N, if ready j then 4*(N:ℝ) else 0) =
      (pick.card:ℝ)*(4*N) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have tails : (∑ _ ∈ Finset.range N, (N:ℝ)/100) = (N:ℝ)^2/100 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [nVisits, Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum each) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, paid, tails]
  exact add_le_add (add_le_add (add_le_add changes le_rfl) le_rfl) le_rfl

end Gap.Target
