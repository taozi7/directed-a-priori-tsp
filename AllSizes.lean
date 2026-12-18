import Gap

/-!
Supplement for the directed a priori TSP review.
With the original Gap project built, run `lake env lean AllSizes.lean` in
its root. The constants in Gap.finite_bounds also work for all n ≥ 2.
No proof files or definitions of the supplied project are modified.
-/
noncomputable section
namespace Review
open Gap Gap.Supremum

def c : ℝ := 1 / (2 * 16384^3)
def C : ℝ := (6 * (2600 * 100000000 * 40000 + 307212))^3 * 8

theorem constants : 0 < c ∧ 0 < C := by norm_num [c, C]

private theorem lower (n : ℕ) (hn : 2 ≤ n) :
    c * n ≤ (Nat.log 2 n : ℝ) * (equalGap n)^3 := by
  by_cases h : 16384 ≤ n
  · obtain ⟨I, hlen, heq, hb, hlow⟩ := Gap.Lower.transfer (@Gap.Grid.reindex) n h
    exact equal_gap_lower (Nat.cast_nonneg _) I hlen heq hb hlow
  have hi : (n : ℝ) ≤ 16384 := by exact_mod_cast (lt_of_not_ge h).le
  have hlog : (1 : ℝ) ≤ Nat.log 2 n := by
    exact_mod_cast (show 1 ≤ Nat.log 2 n from Nat.log_pos (by decide : 1 < 2) hn)
  calc
    c * n ≤ c * 16384 := mul_le_mul_of_nonneg_left hi constants.1.le
    _ ≤ 1 := by norm_num [c]
    _ ≤ _ := one_le_mul_of_one_le_of_one_le hlog (one_le_pow₀ (sandwich_gap hn).1)

private theorem smallerLog {n t : ℕ} (hn : n ≠ 0) (h : ¬ 2^t ≤ n) :
    Nat.log 2 n < t :=
  Nat.log_lt_of_lt_pow hn (Nat.lt_of_not_ge h)

private theorem upperBound (n : ℕ) (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) * (gap n)^3 ≤ C * n := by
  by_cases h : 2^819200 ≤ n
  · exact (Gap.finite_bounds n h).2.2
  have pos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have lognonneg : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  by_cases m : 400^3 ≤ n
  · have hn0 : n ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 2) hn).ne'
    have hlt : Nat.log 2 n < 819200 := smallerLog (t := 819200) hn0 h
    have hlo : (Nat.log 2 n : ℝ) ≤ 819200 := by exact_mod_cast hlt.le
    have hfactor : (819200 : ℝ) * (2 * 921636)^3 ≤ C := by norm_num [C]
    calc
      _ ≤ (Nat.log 2 n : ℝ) * ((2 * 921636 : ℝ)^3 * n) :=
        mul_le_mul_of_nonneg_left (gap_cubic m) lognonneg
      _ = ((Nat.log 2 n : ℝ) * (2 * 921636)^3) * n := (mul_assoc _ _ _).symm
      _ ≤ C * n := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hlo (by norm_num : (0 : ℝ) ≤ (2 * 921636)^3)).trans hfactor) pos
  obtain ⟨he, heq, hg⟩ := sandwich_gap hn
  have hgn : 0 ≤ gap n := (zero_le_one.trans he).trans heq
  have hsmall : (n : ℝ) ≤ 400^3 := by exact_mod_cast (lt_of_not_ge m).le
  have hlog : (Nat.log 2 n : ℝ) ≤ n := by exact_mod_cast Nat.log_le_self 2 n
  have hfactor : ((400 : ℝ)^3)^3 ≤ C := by norm_num [C]
  calc
    _ ≤ (n : ℝ) * (gap n)^3 :=
      mul_le_mul_of_nonneg_right hlog (pow_nonneg hgn _)
    _ = (gap n)^3 * n := mul_comm _ _
    _ ≤ C * n := mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hgn (hg.trans hsmall) 3).trans hfactor) pos

/-- Both literal suprema satisfy the cubed bounds for every size where
    a positive denominator can occur, with the manuscript's constants. -/
theorem all_sizes (n : ℕ) (hn : 2 ≤ n) :
    (1 / (2 * 16384^3) : ℝ) * n ≤ (Nat.log 2 n : ℝ) * (equalGap n)^3 ∧
    (Nat.log 2 n : ℝ) * (equalGap n)^3 ≤ (Nat.log 2 n : ℝ) * (gap n)^3 ∧
    (Nat.log 2 n : ℝ) * (gap n)^3 ≤
      (6 * (2600 * 100000000 * 40000 + 307212) : ℝ)^3 * 8 * n :=
  ⟨lower n hn, gap_compare hn, upperBound n hn⟩

#check Review.all_sizes
#print axioms Review.all_sizes
end Review
end
