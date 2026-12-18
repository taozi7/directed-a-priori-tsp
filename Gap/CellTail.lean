import Gap.WindowProduct

/-!
# Simultaneous occupancy of the fixed cells

The sample is drawn by the product recursion. We count ordered successes
as in `Windows.independent_tail`, avoiding an atom bound. Cells can overlap:
only the coordinates within a fixed cell must be independent.
-/

noncomputable section
namespace Gap.CellTail
open Gap.Model Gap.Windows
variable {V J : Type} [DecidableEq V]

/-- Identifying the sum over a cell with the sum over its enumeration. -/
theorem mass_eq (I : Instance V) {xs : List V} (hd : xs.Nodup) :
    (law I).mass xs.toFinset = mass (law I).p xs := by
  induction xs with
  | nil => simp [Occupancy.Law.mass, mass]
  | cons x xs ih =>
    obtain ⟨hx, hd'⟩ := List.nodup_cons.mp hd
    have hn : x ∉ xs.toFinset := by simpa using hx
    rw [List.toFinset_cons, mass, ← ih hd']
    exact Finset.sum_insert hn

theorem hits_eq (I : Instance V) {xs : List V} (hd : xs.Nodup) (w : List V) :
    (law I).hits xs.toFinset w = hitsIn (sampled w) xs := by
  induction xs with
  | nil => simp [Occupancy.Law.hits, hitsIn]
  | cons x xs ih =>
    obtain ⟨hx, hd'⟩ := List.nodup_cons.mp hd
    have hn : x ∉ xs.toFinset := by simpa using hx
    have he : (law I).hits (x :: xs).toFinset w =
        (if sampled w x then 1 else 0) + (law I).hits xs.toFinset w := by
      rw [List.toFinset_cons]
      exact Finset.sum_insert hn
    rw [he, ih hd']
    cases hv : sampled w x <;> simp [hitsIn, List.filter_cons, hv, Nat.add_comm]

/-- A cell of mass at most 2N has at least 4N hits with probability
at most (2/3)^N. Removing N successes leaves a threshold of 3N. -/
theorem one_cell (I : Instance V) (cell : Finset V) {N : ℕ} (hN : 0 < N)
    (hm : (law I).mass cell ≤ 2*N) :
    (law I).P (fun w => 4*N ≤ (law I).hits cell w) ≤ (2/3:ℝ)^N := by
  have he := mass_eq I cell.nodup_toList
  rw [Finset.toList_toFinset] at he
  have hcap : mass (law I).p cell.toList ≤ ((3*N:ℕ):ℝ) * (2/3) := by
    rw [← he, Nat.cast_mul]
    norm_num
    linarith
  have ht := independent_tail (window_independence I) (by norm_num : (0:ℝ) ≤ 2/3)
    (show 0 < 3*N by omega) N cell.toList cell.nodup_toList hcap
  have eq (w : List V) : (law I).hits cell w = hitsIn (sampled w) cell.toList := by
    simpa only [Finset.toList_toFinset] using hits_eq I cell.nodup_toList w
  simp only [eq, show 3*N + N = 4*N by omega] at ht ⊢
  exact ht

/-- Each block of m trials absorbs a factor 200(m+1). -/
private theorem block {m : ℕ} (hm : 40 ≤ m) : 200*((m:ℝ)+1) ≤ (3/2:ℝ)^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm' : (40:ℝ) ≤ m := by exact_mod_cast hm
    rw [Nat.cast_succ, pow_succ]
    linarith

/-- Explicit comparison with the polynomial number of cells.
Write m=floor(N/100). Then 2N ≤ 200(m+1) ≤ (3/2)^m. -/
theorem polynomial {N : ℕ} (hN : 4000 ≤ N) :
    16 * (N:ℝ)^100 * (2/3:ℝ)^N ≤ 1 := by
  let m := N/100
  have hm : 40 ≤ m := by unfold m; omega
  have hsize : (2:ℝ)*N ≤ 200*((m:ℝ)+1) := by
    exact_mod_cast (show 2*N ≤ 200*(m+1) by unfold m; omega)
  have h₁ : (2:ℝ)*N * (2/3:ℝ)^m ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (hsize.trans (block hm)) (by positivity :
      (0:ℝ) ≤ (2/3:ℝ)^m)).trans ?_
    rw [← mul_pow, show (3/2:ℝ)*(2/3) = 1 by norm_num, one_pow]
  have h₂ : (2/3:ℝ)^N ≤ (2/3:ℝ)^(m*100) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_mul_le_self N 100)
  have h₃ : 16 * (N:ℝ)^100 ≤ ((2:ℝ)*N)^100 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine (mul_le_mul h₃ h₂ (by positivity) (by positivity)).trans ?_
  rw [pow_mul, ← mul_pow]
  exact pow_le_one₀ (by positivity) h₁

/-- A fixed finite family with arbitrary labels. This stronger form counts
the boundary case of exactly 4N hits as exceptional too. -/
theorem uniform_ge (I : Instance V) (S : Finset J) (cell : J → Finset V)
    {n N : ℕ} (hN : 4000 ≤ N) (hn : n ≤ N^100) (count : S.card ≤ n)
    (hm : ∀ i ∈ S, (law I).mass (cell i) ≤ 2*N) :
    (law I).P (fun w => ∃ i ∈ S, 4*N ≤ (law I).hits (cell i) w) ≤ 1/16 := by
  have h := (law I).finite_union S
    (fun i w => 4*N ≤ (law I).hits (cell i) w) ((2/3:ℝ)^N)
    (fun i hi => one_cell I (cell i) (by omega) (hm i hi))
  have hc : (S.card:ℝ) ≤ (N:ℝ)^100 := by exact_mod_cast count.trans hn
  refine h.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
  linarith only [polynomial hN]

/-- The cell-size requirement of the regular sample, with failure
probability at most 1/16. Different cells need no independence. -/
theorem uniform (I : Instance V) (S : Finset J) (cell : J → Finset V)
    {n N : ℕ} (hN : 4000 ≤ N) (hn : n ≤ N^100) (count : S.card ≤ n)
    (hm : ∀ i ∈ S, (law I).mass (cell i) ≤ 2*N) :
    (law I).P (fun w => ∃ i ∈ S, 4*N < (law I).hits (cell i) w) ≤ 1/16 := by
  refine ((law I).mono ?_).trans (uniform_ge I S cell hN hn count hm)
  rintro w ⟨i,hi,hh⟩
  exact ⟨i,hi,hh.le⟩

/-- List-indexed version. Repeated labels are permitted. -/
theorem list_uniform (I : Instance ℕ) (s : List ℕ) (cell : ℕ → Finset ℕ)
    {n N : ℕ} (hN : 4000 ≤ N) (hn : n ≤ N^100) (count : s.length ≤ n)
    (hm : ∀ i ∈ s, (law I).mass (cell i) ≤ 2*N) :
    prob I.p I.vertices (fun w => ∃ i ∈ s, 4*N < (law I).hits (cell i) w) ≤ 1/16 := by
  have h := uniform I s.toFinset cell hN hn (s.toFinset_card_le.trans count)
    (fun i hi => hm i (List.mem_toFinset.mp hi))
  simp only [List.mem_toFinset] at h
  exact h

/-- Vertices outside the enumerated instance never activate. -/
private theorem marginal_le (I : Instance V) (v : V) : (law I).p v ≤ I.p v := by
  by_cases h : v ∈ I.vertices
  · exact (actual_p I h).le
  have he : (law I).p v = 0 := by
    refine (mean_congr I.p I.vertices (event (fun w => trial v w = true))
      (fun _ => 0) ?_).trans (mean_const I.p I.vertices 0)
    intro w hw
    have hv : v ∉ w := fun hw' => h (hw.subset hw')
    simp [event, trial, hv]
  rw [he]
  exact I.pos v

/-- Direct input using the original activation probabilities, without
any additional membership obligations on the cell vertices. -/
theorem product_cells (I : Instance V) (S : Finset J) (cell : J → Finset V)
    {n N : ℕ} (hN : 4000 ≤ N) (hn : n ≤ N^100) (count : S.card ≤ n)
    (hm : ∀ i ∈ S, (∑ v ∈ cell i, I.p v) ≤ 2*N) :
    prob I.p I.vertices (fun w => ∃ i ∈ S, 4*N < (law I).hits (cell i) w) ≤ 1/16 := by
  apply uniform I S cell hN hn count
  intro i hi
  exact (Finset.sum_le_sum (fun v _ => marginal_le I v)).trans (hm i hi)

end Gap.CellTail
end
