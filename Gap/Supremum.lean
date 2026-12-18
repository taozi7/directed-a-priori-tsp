import Gap.Reduction
import Mathlib.Data.Real.Archimedean

/-!
# The adaptivity gaps as suprema

The ambient labels are natural numbers. The support of each instance is
an arbitrary duplicate-free list of length n. Both sets of ratios exclude
zero denominators. They are nonempty for every n ≥ 2, and bounded above
by n. All logarithms below are rounded-down binary logarithms.

The passage to a cubic bound on the supremum uses the least-upper-bound
property one factor at a time. No maximizing instance is needed.
-/
noncomputable section
namespace Gap.Supremum
open Gap.Model

def ratios (n : ℕ) : Set ℝ :=
  {x | ∃ I : Instance ℕ, I.vertices.length = n ∧ 0 < B I ∧ x = P I / B I}

def equalRatios (n : ℕ) : Set ℝ :=
  {x | ∃ I : Instance ℕ, I.vertices.length = n ∧
    (∃ r, ∀ v ∈ I.vertices, I.p v = r) ∧ 0 < B I ∧ x = P I / B I}

def gap (n : ℕ) : ℝ := sSup (ratios n)
def equalGap (n : ℕ) : ℝ := sSup (equalRatios n)

theorem equal_subset (n : ℕ) : equalRatios n ⊆ ratios n := by
  rintro x ⟨I,hv,_,hb,he⟩
  exact ⟨I,hv,hb,he⟩

theorem ratio_bounds {n : ℕ} {x : ℝ} (hx : x ∈ ratios n) : 1 ≤ x ∧ x ≤ n := by
  obtain ⟨I,hv,hb,rfl⟩ := hx
  obtain ⟨_,h1,h2⟩ := sandwich I
  rw [le_div_iff₀ hb, one_mul, div_le_iff₀ hb, ← hv]
  exact ⟨h1,h2⟩

theorem bounded (n : ℕ) : BddAbove (ratios n) :=
  ⟨n,fun _ hx => (ratio_bounds hx).2⟩

theorem equal_bounded (n : ℕ) : BddAbove (equalRatios n) :=
  ⟨n,fun _ hx => (ratio_bounds (equal_subset n hx)).2⟩

private def discrete : Directed ℕ ℝ where
  d i j := if i = j then 0 else 1
  self := by simp
  pos := by intro i j; split <;> norm_num
  tri := by intro i j k; split_ifs <;> norm_num; omega

private def full (n : ℕ) : Instance ℕ where
  D := discrete
  vertices := List.range n
  nodup := List.nodup_range
  p _ := 1
  pos _ := zero_le_one
  le _ := le_rfl

private theorem certain_mean (l : List ℕ) (f : List ℕ → ℝ) :
    mean (fun _ => 1) l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons x xs ih => simp [mean,ih]

/-- A discrete metric with all customers certain provides an admissible
equal-probability instance for each size where two vertices fit. -/
theorem equal_nonempty {n : ℕ} (hn : 2 ≤ n) : (equalRatios n).Nonempty := by
  refine ⟨_,full n, List.length_range, ⟨1,fun _ _ => rfl⟩, ?_, rfl⟩
  change 0 < mean (fun _ => 1) (List.range n) (post (full n))
  rw [certain_mean]
  let s := onSample (List.range n) (List.range n)
  have h0 : 0 ∈ s := by simp [s,onSample]; omega
  have h1 : 1 ∈ s := by simp [s,onSample]; omega
  have hp := best_perm s (cycle discrete)
  have he := Route.arc_cycle discrete (hp.mem_iff.mpr h0) (hp.mem_iff.mpr h1)
  exact lt_of_lt_of_le (by norm_num [discrete]) he

theorem nonempty {n : ℕ} (hn : 2 ≤ n) : (ratios n).Nonempty :=
  (equal_nonempty hn).mono (equal_subset n)

theorem sandwich_gap {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ equalGap n ∧ equalGap n ≤ gap n ∧ gap n ≤ n := by
  obtain ⟨x,hx⟩ := equal_nonempty hn
  exact ⟨(ratio_bounds (equal_subset n hx)).1.trans (le_csSup (equal_bounded n) hx),
    csSup_le_csSup (bounded n) (equal_nonempty hn) (equal_subset n),
    csSup_le (nonempty hn) (fun _ h => (ratio_bounds h).2)⟩

/-- A linear inequality passes to the supremum by dividing out its
positive coefficient. Zero coefficients follow by taking any member. -/
private theorem mul_sup {s : Set ℝ} (hne : s.Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ s, a*x ≤ b) : a*sSup s ≤ b := by
  rcases ha.eq_or_lt with he | hp
  · obtain ⟨x,hx⟩ := hne
    simpa [← he] using h x hx
  rw [mul_comm, ← le_div_iff₀ hp]
  apply csSup_le hne
  intro x hx
  rw [le_div_iff₀ hp,mul_comm]
  exact h x hx

/-- For x,y in the set, the mixed product x^d y is at most the
(d+1)st power of the larger member. This gives an induction replacing
one factor at each step by the least upper bound. -/
theorem pow_sup {s : Set ℝ} (hne : s.Nonempty) (hb : BddAbove s)
    (hs : ∀ x ∈ s, 0 ≤ x) (d : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ s, a*x^d ≤ b) : a*(sSup s)^d ≤ b := by
  obtain ⟨z,hz⟩ := hne
  have hs' : 0 ≤ sSup s := (hs z hz).trans (le_csSup hb hz)
  induction d generalizing a with
  | zero => simpa using h z hz
  | succ d ih =>
    rw [pow_succ, mul_comm (_ ^ d), ← mul_assoc]
    apply ih (mul_nonneg ha hs')
    intro x hx
    rw [mul_right_comm]
    apply mul_sup ⟨z,hz⟩ (mul_nonneg ha (pow_nonneg (hs x hx) d))
    intro y hy
    have hm : max x y ∈ s := by
      rcases le_total x y with e | e
      · rwa [max_eq_right e]
      rwa [max_eq_left e]
    apply le_trans _ (h _ hm)
    rw [pow_succ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha
    exact mul_le_mul (pow_le_pow_left₀ (hs x hx) (le_max_left x y) d) (le_max_right x y)
      (hs y hy) (pow_nonneg (hs _ hm) _)

theorem gap_upper {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ I : Instance ℕ, I.vertices.length = n → 0 < B I → a*P I^3 ≤ b*B I^3) :
    a*(gap n)^3 ≤ b := by
  apply pow_sup (nonempty hn) (bounded n)
    (fun _ hx => zero_le_one.trans (ratio_bounds hx).1) 3 ha
  rintro x ⟨I,hi,hb,rfl⟩
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hb _)]
  exact h I hi hb

theorem equal_gap_lower {n : ℕ} {a b : ℝ} (ha : 0 ≤ a)
    (I : Instance ℕ) (hi : I.vertices.length = n) (he : ∃ r, ∀ v ∈ I.vertices, I.p v = r)
    (hb : 0 < B I) (h : b*B I^3 ≤ a*P I^3) : b ≤ a*(equalGap n)^3 := by
  have hx : P I / B I ∈ equalRatios n := ⟨I,hi,he,hb,rfl⟩
  have hp := zero_le_one.trans (ratio_bounds (equal_subset n hx)).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (le_csSup (equal_bounded n) hx) 3) ha)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hb _)]
  exact h

theorem gap_compare {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 n:ℝ)*(equalGap n)^3 ≤ (Nat.log 2 n:ℝ)*(gap n)^3 := by
  obtain ⟨he,hg,_⟩ := sandwich_gap hn
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans he) hg 3)
    (Nat.cast_nonneg _)

/-- The two literal suprema satisfy the cubed forms of the two-sided
asymptotic estimates with the same pair of constants. -/
def TightGaps : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    c*n ≤ (Nat.log 2 n:ℝ)*(equalGap n)^3 ∧
    (Nat.log 2 n:ℝ)*(equalGap n)^3 ≤ (Nat.log 2 n:ℝ)*(gap n)^3 ∧
    (Nat.log 2 n:ℝ)*(gap n)^3 ≤ C*n

theorem tight (h : Model.Tight) : TightGaps := by
  obtain ⟨⟨C,hC,m,hm,hup⟩,⟨c,hc,l,hl,hlo⟩⟩ := h
  refine ⟨c,C,hc,hC,max m l,by omega,?_⟩
  intro n hn
  obtain ⟨I,hv,he,hb,h₁⟩ := hlo n (by omega)
  refine ⟨equal_gap_lower (Nat.cast_nonneg _) I hv he hb h₁,
    gap_compare (by omega), gap_upper (by omega) (Nat.cast_nonneg _) ?_⟩
  intro J hj hb'
  simpa only [hj] using hup J (by omega) hb'

/-- The literal formulation is equivalent to the per-instance target.
The equal-probability lower bound is supplied by the grid theorem. -/
theorem tight_iff : TightGaps ↔ Model.Tight := by
  refine ⟨?_,tight⟩
  rintro ⟨_,C,_,hC,m,hm,h⟩
  refine ⟨⟨C,hC,m,hm,?_⟩,Gap.lowerEqual⟩
  intro I hi hb
  have hx : P I / B I ∈ ratios I.vertices.length := ⟨I,rfl,hb,rfl⟩
  have hp := pow_le_pow_left₀ (zero_le_one.trans (ratio_bounds hx).1)
    (le_csSup (bounded _) hx) 3
  have he := (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ)
    (Nat.log 2 I.vertices.length))).trans (h _ hi).2.2
  rwa [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hb _)] at he

theorem tight_of_geometry (h : Target.Geometry) : TightGaps :=
  tight (Target.tight_of_geometry h)

/-- Unconditional upper bound on the actual supremum. -/
theorem gap_cubic {n : ℕ} (hn : 400^3 ≤ n) :
    (gap n)^3 ≤ (2*921636:ℝ)^3 * n := by
  rw [← one_mul ((gap n)^3)]
  apply gap_upper (by omega) zero_le_one
  intro I hi _
  simpa only [hi,one_mul] using Cubic.cubic I (by omega)

/-- A second, shorter proof of the weaker cubic upper bound, independent
of the cell, rank and restoration arguments. -/
theorem unconditional :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      c*n ≤ (Nat.log 2 n:ℝ)*(equalGap n)^3 ∧
      (Nat.log 2 n:ℝ)*(equalGap n)^3 ≤ (Nat.log 2 n:ℝ)*(gap n)^3 ∧
      (gap n)^3 ≤ (2*921636:ℝ)^3 * n := by
  obtain ⟨c,hc,m,hm,hlo⟩ := Gap.lowerEqual
  refine ⟨c,hc,max m (400^3),by omega,?_⟩
  intro n hn
  obtain ⟨I,hv,he,hb,h⟩ := hlo n (by omega)
  exact ⟨equal_gap_lower (Nat.cast_nonneg _) I hv he hb h,
    gap_compare (by omega), gap_cubic (by omega)⟩

end Gap.Supremum
end
