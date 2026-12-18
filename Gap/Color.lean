import Gap.Model
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Color a list into equally likely bins

The proof is deterministic. First color the tail for an adjusted cost that
averages over the new element's membership. Insert the new element into a
bin with minimum incremental cost. The input list may have repetitions and
the cost function need not be nonnegative or monotone.
-/
namespace Gap.Color
open Model

variable {V : Type} {K : ℕ}

private theorem minimum {α : Type} (f : α → ℝ) (l : List α) (ne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, f x ≤ f y := by
  induction l with
  | nil => exact False.elim (ne rfl)
  | cons a l ih =>
    by_cases h : l = []
    · subst l
      exact ⟨a, by simp, by simp⟩
    obtain ⟨x, hx, le⟩ := ih h
    rcases le_total (f a) (f x) with lo | lo
    · refine ⟨a, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact lo.trans (le y hy)
    · refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact lo
      · exact le y hy

private theorem average_bound (C : List V → ℝ) (x : V) {p : ℝ} (hp : 0 ≤ p)
    (d : ℝ) (bins : List (List V)) (low : ∀ b ∈ bins, d ≤ C (x :: b) - C b) :
    (bins.map C).sum + bins.length * p * d ≤
      (bins.map (fun b => (1-p)*C b + p*C (x :: b))).sum := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    have h := mul_le_mul_of_nonneg_left (low b (by simp)) hp
    have g := ih (fun t ht => low t (List.mem_cons_of_mem b ht))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- A partition of occurrences into K lists with cost at most K times the
independent Bernoulli mean at probability 1/K. Empty bins are permitted. -/
theorem color (hK : 1 ≤ K) (C : List V → ℝ) (l : List V) :
    ∃ bins : List (List V), bins.length = K ∧ bins.flatten.Perm l ∧
      (bins.map C).sum ≤ (K : ℝ) * Model.mean (fun _ => 1 / (K : ℝ)) l C := by
  induction l generalizing C with
  | nil =>
    refine ⟨List.replicate K [], List.length_replicate, ?_, ?_⟩
    · rw [List.flatten_replicate_nil]
    · rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, Model.mean]
  | cons x xs ih =>
    let p : ℝ := 1 / K
    have kpos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
    have hp : 0 ≤ p := div_nonneg zero_le_one kpos.le
    have kp : (K : ℝ) * p = 1 := by
      unfold p
      rw [mul_comm, div_mul_cancel₀ _ kpos.ne']
    let adj : List V → ℝ := fun b => (1-p)*C b + p*C (x :: b)
    obtain ⟨bins, len, perm, bound⟩ := ih adj
    have ne : bins ≠ [] := List.length_pos_iff.mp (len.symm ▸ hK : 0 < bins.length)
    obtain ⟨b, hb, low⟩ := minimum (fun t => C (x :: t) - C t) bins ne
    have cost := average_bound C x hp (C (x :: b) - C b) bins low
    rw [len, kp, one_mul] at cost
    have avg : Model.mean (fun _ => p) xs adj = Model.mean (fun _ => p) (x :: xs) C := by
      unfold adj
      rw [Model.mean_add, Model.mean_scale, Model.mean_scale, Model.mean]
    rw [avg] at bound
    obtain ⟨u, v, split⟩ := List.mem_iff_append.mp hb
    subst bins
    refine ⟨u ++ (x :: b) :: v, ?_, ?_, ?_⟩
    · simpa using len
    · apply List.Perm.trans _ (perm.cons x)
      rw [List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_cons,
        List.cons_append]
      exact List.perm_middle
    · apply le_trans _ (cost.trans bound)
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      linarith

end Gap.Color
