import Gap.Grid
import Mathlib.Data.Nat.Log

/-!
# Dyadic scales for the upper bound

All quantities here are natural numbers. The logarithm is rounded down.
Choosing the first T with n ≤ T³L gives an upper bound on the overshoot
without extracting a real cube root.
-/

namespace Gap.Scales

/-- Above the cutoff, doubling dominates the growth of the fourth power.
The factor 64 allows both T ≥ L and T ≥ 400 to follow from T ≥ 4L. -/
theorem fourth_power {L : ℕ} (h : 128 ≤ L) : 64 * L^4 ≤ 2^L := by
  induction h with
  | refl => decide
  | @step m hm ih =>
    change 128 ≤ m at hm
    have hp := Nat.pow_le_pow_left (show 8 * (m+1) ≤ 9 * m by omega) 4
    rw [Nat.mul_pow, Nat.mul_pow] at hp
    change 4096 * (m+1)^4 ≤ 6561 * m^4 at hp
    rw [Nat.pow_succ 2 m]
    change 64 * (m+1)^4 ≤ 2^m * 2
    omega

/-- Minimal threshold at the cubic scale, uniformly in the lower cutoff. -/
theorem threshold {n L : ℕ} (hL : 128 ≤ L) (hn : 2^L ≤ n) :
    ∃ T : ℕ, 4*L ≤ T ∧ n ≤ T^3 * L ∧ T^3 * L ≤ 8*n ∧
      ∀ t : ℕ, n ≤ t^3 * L → T ≤ t := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have hl0 : 0 < L := by omega
  obtain ⟨T,ht,hmin⟩ := Gap.Grid.least_exists (P := fun t => n ≤ t^3 * L) (by
    refine ⟨n, ?_⟩
    change n ≤ n^3 * L
    rw [Nat.pow_succ n 2, Nat.mul_comm (n^2), Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos hn0) hl0))
  have hbig : 4*L ≤ T := by
    have hleft : (4*L)^3 * L ≤ n := by
      rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_succ]
      exact Nat.le_trans (fourth_power hL) hn
    have hpow := Nat.le_of_mul_le_mul_right (Nat.le_trans hleft ht) hl0
    exact (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp hpow
  have hpre : (T-1)^3 * L < n :=
    Nat.lt_of_not_ge (fun he => Nat.not_le_of_lt (show T-1 < T by omega) (hmin _ he))
  have hh := Nat.mul_le_mul_right L (Nat.pow_le_pow_left (show T ≤ 2*(T-1) by omega) 3)
  rw [Nat.mul_pow, Nat.mul_assoc] at hh
  exact ⟨T,hbig,ht,Nat.le_trans hh (Nat.mul_le_mul_left 8 hpre.le),hmin⟩

/-- One dyadic interval contains L. The larger cutoff 10L absorbs L⁹. -/
theorem dyadic {L : ℕ} (hL : 0 < L) :
    let J := Nat.log 2 L + 1
    L ≤ 2^J ∧ 2^J ≤ 2*L ∧ J ≤ L ∧ L^9 < 2^(10*L) := by
  dsimp only
  have hne := Nat.ne_of_gt hL
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le, ?_,
    Nat.log_lt_self 2 hne, ?_⟩
  · rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hne)
  · have hh := Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n := L)) (by decide : (9:ℕ) ≠ 0)
    rw [← Nat.pow_mul] at hh
    exact Nat.lt_of_lt_of_le hh (Nat.pow_le_pow_right (by decide) (by omega))

/-- Uniform choice for arbitrary sufficiently large dyadic cutoffs. -/
theorem choose_for {L₀ n : ℕ} (hL : 128 ≤ L₀) (hn : 2^L₀ ≤ n) :
    let L := Nat.log 2 n
    ∃ T J H : ℕ, L₀ ≤ L ∧ 400 ≤ T ∧ L ≤ T ∧ n ≤ T^3*L ∧ T^3*L ≤ 8*n ∧
      L ≤ 2^J ∧ 2^J ≤ 2*L ∧ J ≤ L ∧ L^9 < 2^H := by
  let L := Nat.log 2 n
  have hl : L₀ ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hn0 := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn
  obtain ⟨T,hbig,hlo,hhi,_⟩ := threshold (Nat.le_trans hL hl)
    (Nat.pow_log_le_self 2 (Nat.ne_of_gt hn0))
  exact ⟨T,Nat.log 2 L + 1,10*L,hl,by omega,by omega,hlo,hhi,dyadic (L := L) (by omega)⟩

/-- The fixed cutoff 2¹²⁸. -/
theorem choose {n : ℕ} (hn : 2^128 ≤ n) :
    let L := Nat.log 2 n
    ∃ T J H : ℕ, 400 ≤ T ∧ L ≤ T ∧ n ≤ T^3*L ∧ T^3*L ≤ 8*n ∧
      L ≤ 2^J ∧ 2^J ≤ 2*L ∧ J ≤ L ∧ L^9 < 2^H := by
  obtain ⟨T,J,H,_,h⟩ := choose_for (Nat.le_refl 128) hn
  exact ⟨T,J,H,h⟩

end Gap.Scales
