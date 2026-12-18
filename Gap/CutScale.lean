import Gap.RegularScale
import Gap.Assembly

/-!
# Choosing the cell size and the short-edge threshold

Round the hundredth root of the population up to a power of two.
Choose the time threshold to make the service charge exactly one.
The lower bound on the resulting time budget pays for all discarded
long segments and its upper bound controls the return distance.
-/

noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows

def cellSize (n : ℕ) : ℕ := 2^(Nat.log 2 n / 100 + 1)

def shortTime (N M k g : ℝ) : ℝ := k / (100 * N^3 * M * g)

structure CutScale (n : ℕ) (L M k : ℝ) (g N : ℕ) (t : ℝ) : Prop where
  large : 4000 ≤ N
  cover : n ≤ N^100
  pos : 0 < t
  price : 100 * (N:ℝ) * ((N:ℝ)^2*t) * M * g / k ≤ 1
  back : 4 * (N:ℝ) * ((N:ℝ)^2*t) + 2*t ≤ diameter L g
  restoration : 960 * (2*(L^6)^2 + 1) * L^6 * Assembly.dyadic (Nat.log 2 n) ≤ N
  labels : 3000 * L^6 ≤ N
  prefix_size : 10 * (g:ℝ) * L^6 ≤ N
  discard : 100000 * (N:ℝ)^2 ≤ M*t
  changes : 100000 * (L^6)^2 ≤ N
  window : t*M*(g*(1/k)) ≤ 1

theorem cell_size_bounds {n : ℕ} (hn : n ≠ 0) :
    n ≤ (cellSize n)^100 ∧
    (cellSize n : ℝ)^100 ≤ 2^100 * (n : ℝ) ∧
    (Assembly.dyadic (Nat.log 2 n))^2 ≤ (cellSize n : ℝ) := by
  have h : 2^(Nat.log 2 n / 100 * 100) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_mul_le_self (Nat.log 2 n) 100)).trans (Nat.pow_log_le_self 2 hn)
  unfold cellSize
  refine ⟨?_,?_,?_⟩
  · rw [← Nat.pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · have he : (2^(Nat.log 2 n / 100 + 1))^100 ≤ 2^100*n := by
      rw [Nat.pow_succ 2, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ h
    exact_mod_cast he
  · unfold Assembly.dyadic
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

variable {I : Instance ℕ} {o : ℕ} {s : List ℕ} {T L k : ℝ} {g : ℕ}

theorem cell_growth (h : Input I o s T L k g) (hl : 819200 ≤ L) :
    let N := (cellSize I.vertices.length : ℝ)
    L^40 ≤ N ∧ N^25 ≤ 2^25*T := by
  have hn : I.vertices.length ≠ 0 := Nat.ne_of_gt (List.length_pos_of_mem h.depot)
  obtain ⟨hlo,hhi,_⟩ := regular_growth h hl
  obtain ⟨ha,hb,_⟩ := cell_size_bounds hn
  have hN : (I.vertices.length:ℝ) ≤ (cellSize I.vertices.length:ℝ)^100 := by
    exact_mod_cast ha
  have hL : 1 ≤ L := by linarith
  have hT : 0 < T := by linarith [h.large]
  dsimp only
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (100:ℕ) ≠ 0)).mp
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hL (by decide : 40*100 ≤ 4096)).trans (hlo.trans hN)
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact hb.trans (mul_le_mul_of_nonneg_left hhi (by positivity))

/-- The time budget needed to discard long segments is feasible. -/
theorem discard_slack (h : Input I o s T L k g) (hl : 819200 ≤ L) :
    10000000 * (cellSize I.vertices.length:ℝ)^5 * g ≤ k := by
  have hL : 1 ≤ L := by linarith
  have hT : 1 ≤ T := hL.trans h.comparison
  have ht : 0 < T := by linarith
  have hN := (cell_growth h hl).2
  have hpow := (regular_growth h hl).2.2
  have hg : (g:ℝ)^5 ≤ T := by
    have h' := pow_le_pow_left₀ (Nat.cast_nonneg _) h.small 5
    rw [← pow_mul] at h'
    exact h'.trans ((pow_le_pow_right₀ hL (by decide : 12*5 ≤ 1024)).trans hpow)
  have hc : (10000000:ℝ)^5 * 2^25 ≤ T :=
    (show (10000000:ℝ)^5 * 2^25 ≤ 819200^8 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) hl 8).trans
      ((pow_le_pow_right₀ hL (by decide : 8 ≤ 1024)).trans hpow))
  refine le_trans ?_ h.lower
  apply (pow_le_pow_iff_left₀ (by positivity) ht.le (by decide : (5:ℕ) ≠ 0)).mp
  rw [mul_pow, mul_pow, ← pow_mul]
  calc
    _ ≤ 10000000^5 * (2^25*T) * T :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN (by positivity)) hg (by positivity) (by positivity)
    _ = (10000000^5 * 2^25) * T^2 := by ring
    _ ≤ T * T^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = T^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ hT (by decide)

theorem restoration_scale {N P : ℝ} (hl : 819200 ≤ L) (hn : L^40 ≤ N)
    (hp : 0 ≤ P) (hp2 : P^2 ≤ N) :
    960 * (2*(L^6)^2 + 1) * L^6 * P ≤ N := by
  have hL : 1 ≤ L := by linarith
  have hpos : 0 < L := by linarith
  have h1 : 1 ≤ (L^6)^2 := one_le_pow₀ (one_le_pow₀ hL)
  have h2 : 960 * (2*(L^6)^2 + 1) * L^6 ≤ L^19 := by
    refine (mul_le_mul_of_nonneg_right
      (show 960 * (2*(L^6)^2 + 1) ≤ 2880 * (L^6)^2 by linarith) (by positivity : 0 ≤ L^6)).trans ?_
    rw [mul_assoc, ← pow_mul, ← pow_add]
    exact (mul_le_mul_of_nonneg_right (show 2880 ≤ L by linarith) (by positivity)).trans_eq
      (by ring)
  refine (mul_le_mul_of_nonneg_right h2 hp).trans ?_
  have h3 := (pow_le_pow_right₀ hL (by decide : 19*2 ≤ 40)).trans hn
  have h4 : 0 ≤ N := (sq_nonneg _).trans hp2
  apply (pow_le_pow_iff_left₀ (by positivity) h4 (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow, ← pow_mul, pow_two N]
  exact mul_le_mul h3 hp2 (sq_nonneg _) h4

theorem service_ratio (h : Input I o s T L k g) (hl : 819200 ≤ L) :
    k * L ≤ 2 * (mass I.p s * (g:ℝ)) := by
  have hL : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have ht : 0 < T := hp.trans_le h.comparison
  have hM : 0 ≤ mass I.p s := mass_nonneg I.pos _
  have hg : (1:ℝ) ≤ g := by exact_mod_cast h.positive
  have hc := (pow_le_pow_right₀ hL (by decide : 10 ≤ 1024)).trans
    (regular_growth h hl).2.2
  have hm := (div_le_iff₀ (show 0 < L^8 by positivity)).mp h.enough
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hM hg)
    (show (0:ℝ) ≤ 2 by norm_num))
  apply le_of_mul_le_mul_right _ (show 0 < L^8 by positivity)
  calc
    _ ≤ 2*T*L*L*L^8 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.upper hp.le) (by positivity)
    _ = 2*T*L^10 := by ring
    _ ≤ 2*T*T := mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := by linarith only [hm]

/-- The explicit construction, with all comparisons in the same units
as the real-valued input. -/
theorem cut_scale (h : Input I o s T L k g) (hl : 819200 ≤ L) :
    let n := I.vertices.length
    let N := cellSize n
    let M := mass I.p s
    CutScale n L M k g N (shortTime N M k g) := by
  let n := I.vertices.length
  let N := cellSize n
  let M := mass I.p s
  let t := shortTime N M k g
  have hL : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hk : 0 < k := (hp.trans_le h.comparison).trans_le h.lower
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0:ℝ) < 400) (regular_scale h hl).1
  have hg : (0:ℝ) < g := Nat.cast_pos.mpr h.positive
  have hn : n ≠ 0 := Nat.ne_of_gt (List.length_pos_of_mem h.depot)
  obtain ⟨hcover,_,hP⟩ := cell_size_bounds hn
  have hN : L^40 ≤ (N:ℝ) := (cell_growth h hl).1
  have hsmall : ∀ a : ℕ, a ≤ 40 → L^a ≤ (N:ℝ) :=
    fun _ ha => (pow_le_pow_right₀ hL ha).trans hN
  have hNL : L ≤ (N:ℝ) := by simpa using hsmall 1 (by decide)
  have hN1 : 1 ≤ (N:ℝ) := hL.trans hNL
  have hNP : 0 < (N:ℝ) := hp.trans_le hNL
  have hN3 : 1 ≤ (N:ℝ)^3 := one_le_pow₀ hN1
  have ht : 0 < t := by unfold t shortTime; positivity
  have hcost : 100 * (N:ℝ)^3 * M * g * t = k := by
    unfold t shortTime
    exact mul_div_cancel₀ _ (by positivity)
  have hratio : (N:ℝ)^3 * t * L ≤ 1 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < M * (g:ℝ))
    have hs : k * L ≤ 2 * (M * (g:ℝ)) := service_ratio h hl
    have hprod : 0 < M * (g:ℝ) := by positivity
    rw [← hcost] at hs
    linarith only [hs,hprod]
  change CutScale n L M k g N t
  refine ⟨?_,hcover,ht,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hx : (4000:ℝ) ≤ N := by linarith
    exact_mod_cast hx
  · rw [div_le_iff₀ hk]
    linarith only [hcost]
  · unfold diameter
    rw [le_div_iff₀ hp]
    have hu : 1 ≤ u g := by
      unfold u
      exact_mod_cast (show 1 ≤ 1 + Nat.log 2 g by omega)
    have hTL := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht.le hN3) hp.le
    linarith only [hTL,hratio,hu]
  · exact restoration_scale hl hN (by unfold Assembly.dyadic; positivity) hP
  · calc
      _ ≤ L * L^6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L^7 := by ring
      _ ≤ _ := hsmall 7 (by decide)
  · calc
      _ ≤ L * L^12 * L^6 := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith : 10 ≤ L) h.small hg.le hp.le) (by positivity)
      _ = L^19 := by ring
      _ ≤ _ := hsmall 19 (by decide)
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < 100 * (N:ℝ)^3 * g)
    have hs : 10000000 * (N:ℝ)^5 * g ≤ k := discard_slack h hl
    linarith only [hs,hcost]
  · calc
      _ ≤ L * (L^6)^2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L^13 := by ring
      _ ≤ _ := hsmall 13 (by decide)
  · rw [mul_one_div,← mul_div_assoc,div_le_iff₀ hk]
    have he := mul_le_mul_of_nonneg_right hN3 (show 0 ≤ M * g * t by positivity)
    linarith only [he,hcost,hk]

theorem cut_scale_exists (h : Input I o s T L k g) (hl : 819200 ≤ L) :
    ∃ (N : ℕ) (t : ℝ), CutScale I.vertices.length L (mass I.p s) k g N t :=
  ⟨_,_,cut_scale h hl⟩

end Gap.Target
end
