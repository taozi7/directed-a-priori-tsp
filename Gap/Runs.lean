import Gap.Tracks

/-!
# Heavy-block visits in the reference tour

We first restrict the tour to the selected blocks. This cannot increase
the number of decreases. In each resulting ordered run, all visits to its
first block precede the visits to other blocks. Removing one block at a time
gives at most one segment per selected block in that run.
-/

namespace Gap.Target

private def Homogeneous (b : ℕ → ℕ) (seg : List (List ℕ)) : Prop :=
  ∀ l ∈ seg, ∀ x ∈ l, ∀ y ∈ l, b x = b y

private theorem split_lowest (b : ℕ → ℕ) (a : ℕ) (xs : List ℕ)
    (sorted : Tracks.ordered b xs) (low : ∀ x ∈ xs, a ≤ b x) :
    xs.filter (fun x => decide (b x = a)) ++ xs.filter (fun x => decide (b x ≠ a)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    by_cases eq : b x = a
    · have rest := ih tail (fun y hy => low _ (List.mem_cons_of_mem _ hy))
      rw [List.filter_cons, List.filter_cons]
      simp only [decide_eq_true_eq, if_pos eq, ne_eq, not_true_eq_false, eq, if_false,
        List.cons_append]
      simpa using rest
    · have lower := low x (by simp)
      have none : xs.filter (fun y => decide (b y = a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        have := head y hy
        simp only [decide_eq_true_eq]
        omega
      have all : xs.filter (fun y => decide (b y ≠ a)) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        have := head y hy
        apply decide_eq_true
        omega
      rw [List.filter_cons, List.filter_cons, none, all]
      simp [eq]

private theorem single_run (b : ℕ → ℕ) (xs : List ℕ) (A : Finset ℕ)
    (sorted : Tracks.ordered b xs) (selected : ∀ x ∈ xs, b x ∈ A) :
    ∃ seg : List (List ℕ), seg.flatten = xs ∧ seg.length ≤ A.card ∧ Homogeneous b seg := by
  induction A using Finset.strongInductionOn generalizing xs with
  | _ A ih =>
    cases xs with
    | nil => exact ⟨[], rfl, Nat.zero_le _, by simp [Homogeneous]⟩
    | cons x xs =>
      have first := selected x (by simp)
      let whole := x :: xs
      let head := whole.filter (fun y => decide (b y = b x))
      let tail := whole.filter (fun y => decide (b y ≠ b x))
      have low : ∀ y ∈ whole, b x ≤ b y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact (List.pairwise_cons.mp sorted).1 y hy
      have eq : head ++ tail = whole := split_lowest b (b x) whole sorted low
      have remain (y : ℕ) (hy : y ∈ tail) : b y ∈ A.erase (b x) := by
        obtain ⟨h, ne⟩ := List.mem_filter.mp hy
        exact Finset.mem_erase.mpr ⟨of_decide_eq_true ne, selected y h⟩
      have sorted' : Tracks.ordered b tail := sorted.filter _
      obtain ⟨seg, flat, len, good⟩ := ih _ (Finset.erase_ssubset first) tail sorted' remain
      refine ⟨head :: seg, ?_, ?_, ?_⟩
      · rw [List.flatten_cons, flat]; exact eq
      · rw [List.length_cons, ← Finset.card_erase_add_one first]
        exact Nat.succ_le_succ len
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · intro y hy z hz
          have hy' : b y = b x := of_decide_eq_true (List.mem_filter.mp hy).2
          have hz' : b z = b x := of_decide_eq_true (List.mem_filter.mp hz).2
          exact hy'.trans hz'.symm
        · exact good l hl

private theorem many_runs (b : ℕ → ℕ) (runs : List (List ℕ)) (A : Finset ℕ)
    (sorted : ∀ l ∈ runs, Tracks.ordered b l) (selected : ∀ x ∈ runs.flatten, b x ∈ A) :
    ∃ seg : List (List ℕ), seg.flatten = runs.flatten ∧
      seg.length ≤ runs.length * A.card ∧ Homogeneous b seg := by
  induction runs with
  | nil => exact ⟨[], rfl, Nat.zero_le _, by simp [Homogeneous]⟩
  | cons r rs ih =>
    rw [List.flatten_cons] at selected
    obtain ⟨s₁, f₁, n₁, g₁⟩ := single_run b r A (sorted r (by simp))
      (fun y hy => selected _ (List.mem_append.mpr (Or.inl hy)))
    obtain ⟨s₂, f₂, n₂, g₂⟩ := ih (fun l hl => sorted _ (List.mem_cons_of_mem _ hl))
      (fun y hy => selected _ (List.mem_append.mpr (Or.inr hy)))
    refine ⟨s₁ ++ s₂, ?_, ?_, ?_⟩
    · rw [List.flatten_append, List.flatten_cons, f₁, f₂]
    · rw [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    · intro l hl
      exact (List.mem_append.mp hl).elim (g₁ l) (g₂ l)

/-- The concatenation keeps exactly the selected occurrences in tour order. -/
theorem heavy_partition (b : ℕ → ℕ) (xs : List ℕ) (A : Finset ℕ) :
    ∃ seg : List (List ℕ), seg.flatten = xs.filter (fun x => decide (b x ∈ A)) ∧
      seg.length ≤ (Tracks.decreases b 0 xs + 1) * A.card ∧
      ∀ l ∈ seg, ∀ x ∈ l, ∀ y ∈ l, b x = b y := by
  let ys := xs.filter (fun x => decide (b x ∈ A))
  have sub : ys.Sublist xs := List.filter_sublist
  obtain ⟨runs, flat, good, size⟩ := Tracks.ordered_runs b ys
  have selected : ∀ x ∈ runs.flatten, b x ∈ A := by
    rw [flat]
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨seg, eq, len, hom⟩ := many_runs b runs A (fun l hl => (good l hl).2) selected
  have bound := size.trans (Nat.succ_le_succ (Tracks.shortcut_decreases b sub 0))
  exact ⟨seg, eq.trans flat, len.trans (Nat.mul_le_mul_right A.card bound), hom⟩

/-- The sample segmentation used in the heavy-block branch of Lemma 6.1. -/
theorem heavy_segments (b : ℕ → ℕ) (xs : List ℕ) (A : Finset ℕ) :
    ∃ seg : List (List ℕ), seg.flatten.Sublist xs ∧
      (xs.filter (fun x => decide (b x ∈ A))).length = seg.flatten.length ∧
      seg.length ≤ (Tracks.decreases b 0 xs + 1) * A.card ∧
      ∀ l ∈ seg, ∀ x ∈ l, ∀ y ∈ l, b x = b y := by
  obtain ⟨seg, eq, size, hom⟩ := heavy_partition b xs A
  refine ⟨seg, ?_, congrArg List.length eq.symm, size, hom⟩
  rw [eq]
  exact List.filter_sublist

end Gap.Target
