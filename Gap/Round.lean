import Gap.Model
import Mathlib.Tactic.Positivity

/-!
# Rounding the batch parameter (§4)

The least integer passing the fifth-power test is the ceiling of the
two-fifths power in the manuscript. The integral scale L supplies a finite
witness for this test. The auxiliary logarithm uses base two.
-/
namespace Gap.Round

private theorem bracket (T L k M : ℝ) (hL : 2 ≤ L) (hT : 0 < T)
    (htk : T ≤ k) (hk : k ≤ 2*T*L) (hM : 0 < M)
    (hlo : T^2/L^8 ≤ M) (hhi : M ≤ T^3*L/k) :
    M ≤ k^2*L ∧ (k^2*L)^2 ≤ M^2*(L^12)^5 := by
  have hLp : 0 < L := by linarith
  have hkp := hT.trans_le htk
  constructor
  · apply le_of_mul_le_mul_right _ hkp
    calc
      M*k ≤ T^3*L := (le_div_iff₀ hkp).mp hhi
      _ ≤ k^3*L := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT.le htk _) hLp.le
      _ = k^2*L*k := by ring
  · have hw := (div_le_iff₀ (pow_pos hLp 8)).mp hlo
    have h4 : 4 ≤ L^2 := by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL 2]
    have hu : k^2*L ≤ M*L^13 := by
      calc
        k^2*L ≤ (2*T*L)^2*L :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hkp.le hk _) hLp.le
        _ = 4*L^3*T^2 := by ring
        _ ≤ 4*L^3*(M*L^8) := mul_le_mul_of_nonneg_left hw (by positivity)
        _ = 4*(M*L^11) := by ring
        _ ≤ L^2*(M*L^11) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = M*L^13 := by ring
    calc
      (k^2*L)^2 ≤ (M*L^13)^2 := pow_le_pow_left₀ (by positivity) hu 2
      _ = M^2*L^26 := by ring
      _ ≤ M^2*L^60 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide))
          (sq_nonneg _)
      _ = M^2*(L^12)^5 := by ring

/-- Choose g by the exact lower power comparison. Minimality yields the
matching upper comparison with constant 32, including the endpoint g=1. -/
theorem rounded (T L k M : ℝ) (hL : 2 ≤ L) (hT : 0 < T)
    (htk : T ≤ k) (hk : k ≤ 2*T*L) (hM : 0 < M)
    (hlo : T^2/L^8 ≤ M) (hhi : M ≤ T^3*L/k)
    (hInt : ∃ ℓ : ℕ, L = ℓ) :
    ∃ g : ℕ, 1 ≤ g ∧ (g:ℝ) ≤ L^12 ∧ (k^2*L)^2 ≤ M^2*(g:ℝ)^5 ∧
      M^2*(g:ℝ)^5 ≤ 32*(k^2*L)^2 := by
  obtain ⟨hm, hb⟩ := bracket T L k M hL hT htk hk hM hlo hhi
  obtain ⟨ℓ, hℓ⟩ := hInt
  let pass := fun n : ℕ => (k^2*L)^2 ≤ M^2*(n:ℝ)^5
  have htest : pass (ℓ^12) := by
    unfold pass
    rw [Nat.cast_pow, ← hℓ]
    exact hb
  have hex : ∃ n, pass n := ⟨_, htest⟩
  let g := Nat.find hex
  have hpass : (k^2*L)^2 ≤ M^2*(g:ℝ)^5 := Nat.find_spec hex
  have hg : 1 ≤ g := by
    by_contra h
    have he : g = 0 := by omega
    rw [he, Nat.cast_zero, zero_pow (by decide : 5 ≠ 0), mul_zero] at hpass
    exact (not_lt.mpr hpass) (pow_pos (hM.trans_le hm) _)
  have hsmall : (g:ℝ) ≤ L^12 := by
    rw [hℓ, ← Nat.cast_pow]
    exact Nat.cast_le.mpr (Nat.find_min' hex htest)
  refine ⟨g, hg, hsmall, hpass, ?_⟩
  by_cases h1 : g = 1
  · rw [h1, Nat.cast_one, one_pow, mul_one]
    have hh := pow_le_pow_left₀ hM.le hm 2
    linarith only [hh, sq_nonneg (k^2*L)]
  have hl : g - 1 < g := by omega
  have hm1 : M^2*((g-1:ℕ):ℝ)^5 < (k^2*L)^2 :=
    lt_of_not_ge (Nat.find_min hex hl)
  have h2 : (g:ℝ) ≤ 2*((g-1:ℕ):ℝ) := by
    exact_mod_cast (show g ≤ 2*(g-1) by omega)
  calc
    M^2*(g:ℝ)^5 ≤ M^2*(2*((g-1:ℕ):ℝ))^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _) (sq_nonneg _)
    _ = 32*(M^2*((g-1:ℕ):ℝ)^5) := by ring
    _ ≤ 32*(k^2*L)^2 := mul_le_mul_of_nonneg_left hm1.le (by norm_num)

private theorem power_bound (m : ℕ) : ((1 + m : ℕ):ℝ)^2 ≤ 4*2^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases h : 2 ≤ m
    · have hm : (2:ℝ) ≤ m := by exact_mod_cast h
      have hs : (4:ℝ) ≤ (m:ℝ)^2 := by
        linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hm 2]
      rw [pow_succ (2:ℝ) m]
      simp only [Nat.cast_add, Nat.cast_succ, Nat.cast_one, Nat.cast_zero, zero_add] at ih ⊢
      linarith only [ih, hs]
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> norm_num

/-- A base-two integer logarithm with a nonzero value at g=1. -/
theorem log_bound (g : ℕ) (hg : 1 ≤ g) : ((1 + Nat.log 2 g : ℕ):ℝ)^2 ≤ 4*g := by
  have hp : (2:ℝ)^(Nat.log 2 g) ≤ g := by
    exact_mod_cast Nat.pow_log_le_self 2 (show g ≠ 0 by omega)
  exact (power_bound _).trans (mul_le_mul_of_nonneg_left hp (by norm_num))

end Gap.Round
