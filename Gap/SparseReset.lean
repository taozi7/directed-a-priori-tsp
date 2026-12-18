import Gap.Reset
import Gap.Tracks
import Mathlib.Tactic.Positivity

/-!
# Restoring a whole region at the cost of its small classes

The label type is fixed across the entire region. Stable intervals and
invariant blocks are used only inside the proof. No external lists of
intervals, class identifiers, or bijections between their label types are
needed. A change cell costs nothing because its available reward is zero.
-/
noncomputable section
namespace Gap.SparseReset
open Tracks
open scoped Classical

variable {I V : Type} {B P D : ℝ}

/-- It suffices that each label belongs to some invariant block with a
bounded exponential factor. Overlaps are harmless, since each subsequent
block is intersected with the remaining labels. -/
theorem by_blocks [DecidableEq I] {l : Reset.Tape I} (hB : 0 ≤ B) (hP : 0 ≤ P)
    (blocks : ∀ i : I, ∃ u : Finset I, i ∈ u ∧ (10:ℝ)^u.card ≤ P ∧
      ∀ t ∈ l, Reset.OnSet u t.p)
    {s : Finset I} (valid : Reset.Valid s l B) :
    Reset.Restores s l (s.card * P * B) := by
  by_cases empty : s = ∅
  · subst s
    have total : Reset.total (∅ : Finset I) l = 0 := by
      clear valid blocks
      induction l <;> simp [Reset.total, *]
    exact ⟨0, Reset.bridge (by simp), by simp [total]⟩
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨u, hu, small, keep⟩ := blocks i
  let v := s ∩ u
  have ne : v.Nonempty := ⟨i, Finset.mem_inter.mpr ⟨hi, hu⟩⟩
  have sub : v ⊆ s := Finset.inter_subset_left
  have kv : ∀ t ∈ l, Reset.OnSet v t.p := by
    intro t ht x
    simp only [v, Finset.mem_inter, (valid t ht).1 x, keep t ht x]
  have kc : ∀ t ∈ l, Reset.OnSet (s \ v) t.p := by
    intro t ht x
    simp only [Finset.mem_sdiff, (valid t ht).1 x, kv t ht x]
  have main := Reset.restore hB (valid.restrict sub kv)
  have lt := Finset.card_lt_card (Finset.sdiff_ssubset sub ne)
  have rem := by_blocks hB hP blocks (valid.restrict Finset.sdiff_subset kc)
  have full := rem.union main Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset sub] at full
  apply full.mono
  have cost : (10:ℝ)^v.card ≤ (v.card : ℝ) * P :=
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10)
      (Finset.card_le_card (show v ⊆ u from Finset.inter_subset_right))).trans small).trans
      (le_mul_of_one_le_left hP (by exact_mod_cast Finset.one_le_card.mpr ne))
  have eq : ((s \ v).card : ℝ) + v.card = s.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  rw [← eq, add_mul, add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right cost hB)
termination_by s.card
decreasing_by exact lt

section Stable
variable [Fintype I] [DecidableEq I]

/-- All steps on this interval preserve one equivalence relation. A large
class is handled using singletons because each of its labels is fixed. -/
theorem partition (R : I → I → Prop) (equiv : Equivalence R)
    {l : Reset.Tape I} (valid : Reset.Valid Finset.univ l B)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (small : ∀ q : ℕ, (q : ℝ) ≤ 1 + 4/D → (10 : ℝ)^q ≤ P)
    (same : ∀ t ∈ l, ∀ i, R i (t.p i))
    (fixed : ∀ t ∈ l, ∀ i,
      1 + 4/D < (Fintype.card {k : I // R i k} : ℝ) → t.p i = i) :
    Reset.Restores Finset.univ l (Fintype.card I * P * B) := by
  apply by_blocks hB hP _ valid
  intro i
  by_cases big : 1 + 4/D < (Fintype.card {k : I // R i k} : ℝ)
  · refine ⟨{i}, by simp, ?_, ?_⟩
    · apply small
      simp only [Finset.card_singleton, Nat.cast_one]
      exact le_add_of_nonneg_right (div_nonneg (by norm_num) hD)
    · intro t ht
      apply Reset.onSet_of_maps
      intro x hx
      rw [Finset.mem_singleton.mp hx, fixed t ht i big]
      exact Finset.mem_singleton_self _
  · refine ⟨Finset.univ.filter (R i),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, equiv.refl i⟩, ?_, ?_⟩
    · rw [← Fintype.card_subtype (R i)]
      exact small _ (le_of_not_gt big)
    · intro t ht
      apply Reset.onSet_of_maps
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        equiv.trans (Finset.mem_filter.mp hx).2 (same t ht x)⟩

end Stable

/-- The indices of an interval, with a included and b excluded. -/
def indices (a b : ℕ) := (List.range (b-a)).map (fun j => a+j)

theorem mem_indices {a b j : ℕ} (h : j ∈ indices a b) : a ≤ j ∧ j < b := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  have hk' := List.mem_range.mp hk
  omega

theorem cut {a b : ℕ} (le : a ≤ b) :
    List.range a ++ indices a b = List.range b := by
  unfold indices
  rw [← List.range_add, Nat.add_sub_of_le le]

/-- One run of consecutive stable cells has a common partition. Its cost
bound is independent of the length of the run. -/
theorem run [Fintype I] [DecidableEq I] {A : ℕ → I → I → Prop}
    {N Q a b : ℕ} (t : ℕ → Reset.Step I) (hq : Fintype.card I ≤ Q)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (cap : ∀ j < N, (∑ i, (t j).w i) ≤ B)
    (small : ∀ q : ℕ, (q : ℝ) ≤ 1 + 4/D → (10 : ℝ)^q ≤ P)
    (same : ∀ j < N, Stable A N j → ∀ i, Same A N j i ((t j).p i))
    (fixed : ∀ j < N, Stable A N j → ∀ i,
      1 + 4/D < (Fintype.card {k : I // Same A N j i k} : ℝ) → (t j).p i = i)
    (end_le : b ≤ N) (stable : ∀ j, a ≤ j → j < b → Stable A N j) :
    Reset.Restores Finset.univ ((indices a b).map t) (Q * P * B) := by
  let l := (indices a b).map t
  have valid : Reset.Valid Finset.univ l B := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
    exact ⟨fun _ => by simp, cap j ((mem_indices hj).2.trans_le end_le)⟩
  have eq (j) (hj : j ∈ indices a b) : Same A N a = Same A N j := by
    obtain ⟨ha, hb⟩ := mem_indices hj
    exact funext fun i => funext fun k => propext
      (same_on_interval ha (fun x hx h => stable x hx (h.trans hb)) i k)
  apply Reset.Restores.mono _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hP) hB)
  apply partition (Same A N a) (Same.equivalence _ _ _) valid hB hP hD small
  · intro u hu
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
    obtain ⟨ha, hb⟩ := mem_indices hj
    rw [eq j hj]
    exact same j (hb.trans_le end_le) (stable j ha hb)
  · intro u hu
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
    obtain ⟨ha, hb⟩ := mem_indices hj
    rw [eq j hj]
    exact fixed j (hb.trans_le end_le) (stable j ha hb)

/-- Keep the last stable run pending. Each change finishes one run, then
contributes a single unrewarded identity step. -/
theorem scan [Fintype I] (A : ℕ → I → I → Prop) (N : ℕ) (t : ℕ → Reset.Step I)
    {C : ℝ}
    (segment : ∀ a b, b ≤ N → (∀ j, a ≤ j → j < b → Stable A N j) →
      Reset.Restores Finset.univ ((indices a b).map t) C)
    (zero : ∀ j < N, ¬ Stable A N j → (∑ i, (t j).w i) = 0) :
    Reset.Restores Finset.univ ((List.range N).map t)
      ((((changes A N N).card : ℝ) + 1) * C) := by
  have processed (n : ℕ) (le : n ≤ N) :
      ∃ a ≤ n, (∀ j, a ≤ j → j < n → Stable A N j) ∧
        Reset.Restores Finset.univ ((List.range a).map t) ((changes A N n).card * C) := by
    induction n with
    | zero =>
      refine ⟨0, le_rfl, by intros; omega, ?_⟩
      simpa [changes] using Reset.Restores.nil (Finset.univ : Finset I)
    | succ n ih =>
      obtain ⟨a, an, stable, first⟩ := ih (by omega)
      by_cases st : Stable A N n
      · have eq : changes A N (n+1) = changes A N n := by
          simp [changes, Finset.range_add_one, Finset.filter_insert, st]
        refine ⟨a, by omega, ?_, by rw [eq]; exact first⟩
        intro j aj jn
        rcases Nat.lt_succ_iff_lt_or_eq.mp jn with lt | rfl
        · exact stable j aj lt
        · exact st
      · have eq : changes A N (n+1) = insert n (changes A N n) := by
          simp [changes, Finset.range_add_one, Finset.filter_insert, st]
        have fresh : n ∉ changes A N n := by simp [changes]
        have valid : Reset.Valid Finset.univ [t n] 0 := by
          intro u hu
          rw [List.mem_singleton.mp hu]
          exact ⟨fun _ => by simp, (zero n le st).le⟩
        have next := (first.append (segment a n (by omega) stable)).append
          (Reset.discard valid le_rfl)
        rw [← List.map_append, cut an, add_zero] at next
        refine ⟨n+1, le_rfl, by intros; omega, ?_⟩
        rw [List.range_succ, List.map_append, eq, Finset.card_insert_of_not_mem fresh,
          Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact next
  obtain ⟨a, an, stable, first⟩ := processed N le_rfl
  have final := first.append (segment a N le_rfl stable)
  rw [← List.map_append, cut an] at final
  rw [add_mul, one_mul]
  exact final

/-- A single region can be handled with its original label set, including
when no change occurs. The cost is bounded by the possible number of stable
runs times the class budget per run. -/
theorem restore {I V : Type} [Fintype I] [DecidableEq I] (cells : ℕ → Cell I V)
    (N Q : ℕ) (t : ℕ → Reset.Step I) {B P D : ℝ}
    (hq : Fintype.card I ≤ Q) (hq1 : 1 ≤ Q) (hB : 0 ≤ B) (hP : 1 ≤ P) (hD : 0 ≤ D)
    (cap : ∀ j < N, (∑ i, (t j).w i) ≤ B)
    (small : ∀ q : ℕ, (q : ℝ) ≤ 1 + 4/D → (10 : ℝ)^q ≤ P)
    (same : ∀ j < N, Stable (steps cells) N j →
      ∀ i, Same (steps cells) N j i ((t j).p i))
    (fixed : ∀ j < N, Stable (steps cells) N j → ∀ i,
      1 + 4/D < (Fintype.card {k : I // Same (steps cells) N j i k} : ℝ) → (t j).p i = i)
    (zero : ∀ j < N, ¬ Stable (steps cells) N j → (∑ i, (t j).w i) = 0) :
    Reset.Restores Finset.univ ((List.range N).map t) ((2 * (Q:ℝ)^2 + 1) * Q * P * B) := by
  have hp : 0 ≤ P := zero_le_one.trans hP
  have qp : (0:ℝ) < Q := Nat.cast_pos.mpr hq1
  have runs := scan (steps cells) N t (C := Q * P * B)
    (fun _ _ e stable => run t hq hB hp hD cap small same fixed e stable) zero
  have count : ((changes (steps cells) N N).card : ℝ) ≤ 2*(Q:ℝ)^2 := by
    exact_mod_cast changes_le (steps_id cells) N Q hq
  apply runs.mono
  calc
    _ ≤ (2*(Q:ℝ)^2+1) * (Q*P*B) :=
      mul_le_mul_of_nonneg_right (add_le_add count le_rfl) (by positivity)
    _ = _ := by ring

end Gap.SparseReset
