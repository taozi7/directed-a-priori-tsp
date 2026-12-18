import Gap.CutScale

/-!
# Aggregating the restored service counts

The losses from discarded segments are paid once over all regions.
The charges for changed cells, poor cells and restoration are summed
with their region multiplicity. The proof does not require that all
regions have the same number of tracks or the same number of active cells.
-/

namespace Gap.Target
open Gap.Model Gap.Windows

variable {I : Instance ℕ} {o N g : ℕ} {s : List ℕ} {T L k t : ℝ}

/-- Every admissible time cutoff is at most one. -/
theorem region_time (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t) : t ≤ 1 := by
  let M := mass I.p s
  have hm : 0 < M := lt_of_lt_of_le (by norm_num : (0:ℝ) < 400) (regular_scale h hl).1
  have hg : (0:ℝ) < g := Nat.cast_pos.mpr h.positive
  have hk : 0 < k := by linarith only [h.large,h.lower]
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := sc.large; omega)
  have htp := sc.pos
  have h₁ : k ≤ 2 * (M * g) := (le_mul_of_one_le_right hk.le
    (by linarith : 1 ≤ L)).trans (service_ratio h hl)
  have h₂ : 100 * N * ((N:ℝ)^2*t) * M * g ≤ k := by
    simpa using (div_le_iff₀ hk).mp sc.price
  have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ hn (n := 3))
    (by positivity : 0 ≤ t*M*g)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < M * g)
  linarith only [h₁,h₂,h₃,mul_pos hm hg]

theorem region_mass (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t) :
    2 * (N:ℝ)^2 ≤ mass I.p s := by
  have hu := mul_le_mul_of_nonneg_left (region_time h hl sc) (mass_nonneg I.pos s)
  linarith only [sc.discard,hu,sq_nonneg (N:ℝ)]

theorem cell_size_mass (h : Input I o s T L k g) (hl : 819200 ≤ L) :
    2 * (cellSize I.vertices.length:ℝ)^2 ≤ mass I.p s :=
  region_mass h hl (cut_scale h hl)

/-- Aggregate the region inequalities. Here v counts visits, z counts
visits on large classes, f counts active cells, y counts services after
restoration, and l counts visits lost to discarded segments. -/
theorem region_count (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t)
    {B : ℕ} (bound : (B:ℝ)*N ≤ 2*mass I.p s / N)
    (v z f y l : Fin B → ℝ)
    (count : ∀ a, v a ≤ l a + (2*(L^6)^2)*(4*N) + (N:ℝ)^2/100 + z a + f a*(4*N))
    (cells : ∀ a, f a ≤ N)
    (recover : ∀ a,
      f a*(10*N*g)/2 - (2*(L^6)^2+1)*L^6*Assembly.dyadic (Nat.log 2 I.vertices.length)*
        (10*N*g) ≤ y a ∧ y a ≤ f a*(10*N*g))
    (visits : 3*mass I.p s/8 ≤ ∑ a, v a)
    (loss : ∑ a, l a ≤ 16*(N:ℝ)^2/t)
    (large : ∑ a, z a ≤ mass I.p s / 12) :
    mass I.p s*g/8 ≤ ∑ a, y a ∧ ∑ a, y a ≤ 20*mass I.p s*g := by
  let M := mass I.p s
  let P := Assembly.dyadic (Nat.log 2 I.vertices.length)
  let Q := L^6
  have hM : 400 ≤ M := (regular_scale h hl).1
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by have := sc.large; omega)
  have hg : (0:ℝ) ≤ g := Nat.cast_nonneg _
  have hsize : (B:ℝ)*N*N ≤ 2*M := (le_div_iff₀ hN).mp bound
  have hlost : (∑ a, l a) ≤ M/6250 := by
    apply loss.trans
    apply (div_le_iff₀ sc.pos).mpr
    change 16*(N:ℝ)^2 ≤ mass I.p s/6250 * t
    linarith only [sc.discard]
  have hchanges : (B:ℝ)*(2*Q^2*(4*N)) ≤ M/6250 := by
    have hc : 100000 * Q^2 ≤ N := sc.changes
    linarith only [hsize,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (B:ℝ)*N)]
  have hpoor : (B:ℝ)*((N:ℝ)^2/100) ≤ M/50 := by linarith only [hsize]
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun a _ => count a)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_mul] at hv
  have hf : M/4 ≤ (∑ a, f a)*(4*N) := by
    unfold M Q at *
    linarith only [hM,hlost,hchanges,hpoor,hv,visits,large]
  have hpay : (B:ℝ)*((2*Q^2+1)*Q*P*(10*N*g)) ≤ M*g/48 := by
    have hr : 960*(2*Q^2+1)*Q*P ≤ N := sc.restoration
    have hc := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (B:ℝ)*N*g)
    linarith only [hc,mul_le_mul_of_nonneg_right hsize hg]
  constructor
  · have hy := Finset.sum_le_sum (s := Finset.univ) (fun a _ => (recover a).1)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_div_assoc,← Finset.sum_mul] at hy
    have hm : 0 ≤ M := by linarith
    change M*g/8 ≤ _
    unfold P Q at hpay
    linarith only [mul_le_mul_of_nonneg_right hf hg,mul_nonneg hm hg,hpay,hy]
  · have hy := Finset.sum_le_sum (s := Finset.univ) (fun a _ => (recover a).2)
    rw [← Finset.sum_mul] at hy
    have hc := Finset.sum_le_sum (s := Finset.univ) (fun a _ => cells a)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
    have hh := (mul_le_mul_of_nonneg_right hc hN.le).trans hsize
    change _ ≤ 20*M*g
    linarith only [hy,mul_le_mul_of_nonneg_right hh hg]

end Gap.Target
