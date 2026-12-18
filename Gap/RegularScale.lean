import Gap.Geometry

/-!
# Uniform estimates for regular samples

Use two consecutive binary logarithms to compare L with the population.
The intermediate exponent 4096 gives a single estimate for all the
polynomial factors in the mass and sample error bounds.
-/

namespace Gap.Target
open Gap.Model Gap.Windows

set_option exponentiation.threshold 4096 in
theorem log_power_bound {n : ℕ} (h : 819200 ≤ Nat.log 2 n) :
    (Nat.log 2 n)^4096 ≤ n := by
  let l := Nat.log 2 n
  have hn : n ≠ 0 := by intro he; simp [he] at h
  have hl : 819200 ≤ l := h
  have hm : 17 ≤ Nat.log 2 l :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) ((by decide : 2^17 ≤ 819200).trans hl)
  have aux : ∀ m : ℕ, 17 ≤ m → (m+1)*4096 ≤ 2^m := by
    intro m h₁
    induction h₁ with
    | refl => decide
    | @step m _ ih => rw [Nat.pow_succ 2 m]; omega
  have hbit := (aux _ hm).trans (Nat.pow_log_le_self 2 (by omega : l ≠ 0))
  calc
    l^4096 ≤ (2^(Nat.log 2 l+1))^4096 :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) l).le _
    _ = 2^((Nat.log 2 l+1)*4096) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^l := Nat.pow_le_pow_right (by decide) hbit
    _ ≤ n := Nat.pow_log_le_self _ hn

variable {I : Instance ℕ} {o : ℕ} {s : List ℕ} {T L k : ℝ} {g : ℕ}

theorem regular_growth (h : Input I o s T L k g) (hl : 819200 ≤ L) :
    L^4096 ≤ (I.vertices.length:ℝ) ∧ (I.vertices.length:ℝ) ≤ T^4 ∧ L^1024 ≤ T := by
  have hL : 0 < L := by linarith
  have hT : 0 < T := hL.trans_le h.comparison
  have hl' : 819200 ≤ Nat.log 2 I.vertices.length := by
    rw [h.log] at hl
    exact_mod_cast hl
  have hlow : L^4096 ≤ (I.vertices.length:ℝ) := by
    rw [h.log]
    exact_mod_cast log_power_bound hl'
  have hhigh : (I.vertices.length:ℝ) ≤ T^4 := by
    rw [pow_succ T 3]
    exact h.size.trans (mul_le_mul_of_nonneg_left h.comparison (by positivity))
  refine ⟨hlow,hhigh,?_⟩
  apply (pow_le_pow_iff_left₀ (by positivity) hT.le (by decide : (4:ℕ) ≠ 0)).mp
  rw [← pow_mul]
  exact hlow.trans hhigh

/-- The error estimate requires only the size bound k⁴ and g⁵⁰ ≤ k. -/
theorem regular_error {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ k^4)
    (hk : 32 ≤ k) (hg : (g:ℝ)^50 ≤ k) :
    2 * (m^2 * (g*(1/k))^50) ≤ 1/16 := by
  have hk' : 0 < k := by linarith
  have h1 := pow_le_pow_left₀ hm hm' 2
  rw [← pow_mul] at h1
  have h2 : 32 * (m^2 * (g:ℝ)^50) ≤ k^50 := by
    calc
      _ ≤ k * (k^(4*2) * k) := mul_le_mul hk
        (mul_le_mul h1 hg (by positivity) (by positivity)) (by positivity) hk'.le
      _ = k^10 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ k) (by decide)
  rw [← mul_div_assoc, mul_one, div_pow, ← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [h2]

theorem regular_scale (h : Input I o s T L k g) (hl : 819200 ≤ L) :
    400 ≤ mass I.p s ∧ 2 * ((s.length:ℝ)^2 * (g*(1/k))^50) ≤ 1/16 ∧
    (g:ℝ)*(1/k) ≤ 1 ∧ 16 ≤ L^5 := by
  obtain ⟨_,hsize,hgrowth⟩ := regular_growth h hl
  have hL : 1 ≤ L := by linarith
  have hT : 1 ≤ T := hL.trans h.comparison
  have hk : 32 ≤ k := by linarith only [h.large,h.lower]
  have hk' : 0 < k := by linarith
  have hls : (s.length:ℝ) ≤ k^4 :=
    ((Nat.cast_le.mpr (h.distinct.subperm h.clients).length_le).trans hsize).trans
      (pow_le_pow_left₀ (by linarith : 0 ≤ T) h.lower 4)
  have hg : (g:ℝ)^50 ≤ k := by
    have hg' := pow_le_pow_left₀ (Nat.cast_nonneg g) h.small 50
    rw [← pow_mul] at hg'
    exact hg'.trans ((pow_le_pow_right₀ hL (by decide : 12*50 ≤ 1024)).trans
      (hgrowth.trans h.lower))
  refine ⟨?_,regular_error (Nat.cast_nonneg s.length) hls hk hg,?_,?_⟩
  · apply le_trans _ h.enough
    have h0 : 0 < L := by linarith
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ L * L^8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L^9 := by rw [mul_comm,← pow_succ]
      _ ≤ T := (pow_le_pow_right₀ hL (by decide : 9 ≤ 1024)).trans hgrowth
      _ ≤ T^2 := by simpa using pow_le_pow_right₀ hT (by decide : 1 ≤ 2)
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ hk',one_mul]
    exact h.small.trans ((pow_le_pow_right₀ hL (by decide : 12 ≤ 1024)).trans
      (hgrowth.trans h.lower))
  · have := pow_le_pow_right₀ hL (by decide : 1 ≤ 5)
    rw [pow_one] at this
    linarith

end Gap.Target
