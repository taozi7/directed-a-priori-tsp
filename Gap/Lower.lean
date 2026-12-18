import Gap.Model
import Gap.Grid
import Mathlib.Tactic.Positivity

/-!
# Linking the integer grid proof to the real optimizations
Every bound is explicit and holds for all n ≥ 16384. The integer trials are
normalized by k^n and linked to the actual order and sample in Model.
-/
noncomputable section
namespace Gap.Lower
open Gap.Model
variable {C k n : ℕ}

def metric (c : ℕ → Fin C) : Directed ℕ ℝ where
  d x y := Grid.dist c x y
  self v := by simp
  pos v w := Nat.cast_nonneg _
  tri v w z := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Grid.dist_triangle c v w z)
    rw [Nat.cast_add] at h
    exact h

def grid (n : ℕ) (hk : 1 ≤ k) (c : ℕ → Fin C) : Instance ℕ where
  D := metric c
  vertices := List.range n
  nodup := List.nodup_range
  p _ := 1 / k
  pos _ := by positivity
  le _ := by
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact (div_le_self (by norm_num) h)

theorem cost_coe (c : ℕ → Fin C) (l : List ℕ) :
    cycle (metric c) l = (Grid.cycle c l : ℝ) := by
  have eq (s x : ℕ) (xs : List ℕ) :
      walk (metric c) x xs s = (Grid.remaining c s x xs : ℝ) := by
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih => rw [walk, Grid.remaining, Nat.cast_add, ih]; rfl
  cases l with
  | nil => simp [cycle, Grid.cycle]
  | cons x xs => exact eq x x xs

theorem mean_snoc (p : ℕ → ℝ) (l : List ℕ) (x : ℕ) (f : List ℕ → ℝ) :
    mean p (l ++ [x]) f =
      (1-p x)*mean p l f + p x*mean p l (fun a => f (a ++ [x])) := by
  induction l generalizing f with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, mean]
    rw [ih f, ih (fun a => f (i::a))]
    ring

theorem active_step (n : ℕ) (a : Grid.Active) (b : Bool) :
    Grid.activeList (n+1) (Grid.put a n b) =
      Grid.activeList n a ++ (if b then [n] else []) := by
  have e : (List.range n).filter (Grid.put a n b) = Grid.activeList n a := by
    apply List.filter_congr
    intro i hi
    simp [Grid.put, Nat.ne_of_lt (List.mem_range.mp hi)]
  unfold Grid.activeList at *
  rw [List.range_succ, List.filter_append, e]
  cases b <;> simp [Grid.put]

/-- The same normalization applies to any integer-valued scenario cost.
f and g need only agree on the actual list of active positions. -/
theorem normalize_trials (hk : 1 ≤ k) (n : ℕ)
    (f : List ℕ → ℝ) (g : Grid.Active → ℕ)
    (eq : ∀ a, f (Grid.activeList n a) = (g a : ℝ)) :
    (k:ℝ)^n * mean (fun _ => 1 / (k:ℝ)) (List.range n) f =
      (Grid.trials k n g : ℝ) := by
  induction n generalizing f g with
  | zero => simpa [Grid.activeList, Grid.trials, mean] using eq (fun _ => false)
  | succ n ih =>
    have off := ih f (fun a => g (Grid.put a n false)) (fun a => by
      simpa [active_step] using eq (Grid.put a n false))
    have onBit := ih (fun s => f (s ++ [n])) (fun a => g (Grid.put a n true))
      (fun a => by simpa [active_step] using eq (Grid.put a n true))
    have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
    have h1 := mul_one_div_cancel hk'.ne'
    have h0 : (k:ℝ) * (1 - 1/k) = k - 1 := by rw [mul_sub, mul_one, h1]
    rw [List.range_succ, mean_snoc, Grid.trials, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hk, Nat.cast_one, ← onBit, ← off, pow_succ]
    rw [mul_assoc, mul_add (k:ℝ), ← mul_assoc (k:ℝ), h0, ← mul_assoc (k:ℝ), h1]
    ring

theorem fixed_cost (hk : 1 ≤ k) (c : ℕ → Fin C) (l : List ℕ)
    (hl : l.Perm (List.range n)) :
    (k:ℝ)^n * expected (grid n hk c) l =
      (Grid.trials k n (fun a => Grid.cycle c (l.filter a)) : ℝ) := by
  apply normalize_trials hk n (fun s => cycle (metric c) (onSample s l))
  intro a
  rw [cost_coe]
  have e : onSample (Grid.activeList n a) l = l.filter a := by
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.mp (hl.mem_iff.mp hi)
    simp [Grid.activeList, hi']
  rw [e]

theorem adaptive_cost (hk : 1 ≤ k) (c : ℕ → Fin C) (n : ℕ) :
    (k:ℝ)^n * B (grid n hk c) ≤ (Grid.post n k c : ℝ) := by
  let I := grid n hk c
  let bestNat (a : Grid.Active) :=
    best (onSample (Grid.activeList n a) (List.range n)) (cycle (metric c))
  have e : (k:ℝ)^n * B I =
      (Grid.trials k n (fun a => Grid.cycle c (bestNat a)) : ℝ) :=
    normalize_trials hk n (Model.post I) _ (fun a => cost_coe c (bestNat a))
  refine e.trans_le (Nat.cast_le.mpr (Grid.trials_le ?_))
  intro a
  have h : onSample (Grid.activeList n a) (List.range n) = Grid.activeList n a := by
    apply List.filter_congr
    intro i hi
    simp [Grid.activeList, List.mem_range.mp hi]
  have ha := Grid.adaptive_perm n c a
  rw [← h] at ha
  have hc : cycle (metric c) (bestNat a) ≤ cycle (metric c) (Grid.adaptive n c a) :=
    min_le _ (cycle (metric c)) _ ha
  rw [cost_coe, cost_coe] at hc
  exact Nat.cast_le.mp hc

theorem scale (n k : ℕ) (hn : 2 ≤ n) (hl : n ≤ k^3 * Grid.bits n)
    {x y : ℝ} (hy : 0 ≤ y) (bound : k*y ≤ 16384*x) :
    (1 / (2 * 16384^3) : ℝ) * n * y^3 ≤ (Nat.log 2 n : ℝ) * x^3 := by
  have hb : Grid.bits n ≤ 2 * Nat.log 2 n := by
    unfold Grid.bits
    rw [Nat.log2_eq_log_two]
    have := Nat.log_pos (by decide : 1 < 2) hn
    omega
  have hn' : (n:ℝ) ≤ (k:ℝ)^3 * (2 * (Nat.log 2 n:ℝ)) := by
    exact_mod_cast hl.trans (Nat.mul_le_mul_left _ hb)
  have hc := pow_le_pow_left₀ (by positivity) bound 3
  have h2 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))
  have h3 := mul_le_mul_of_nonneg_right hn' (pow_nonneg hy 3)
  linarith only [h2,h3]
/-- This parameter is discharged by the reindexing proof, not postulated. -/
theorem transfer
    (relabel : ∀ {C : ℕ} (c : ℕ → Fin C) {n k : ℕ} {l : List ℕ},
       l.Perm (List.range n) → ∃ d : ℕ → Fin C,
        Grid.trials k n (fun a => Grid.cycle c (l.filter a)) =
          Grid.trials k n (Grid.cost n d)) :
    ∀ n : ℕ, 16384 ≤ n → ∃ I : Instance ℕ,
      I.vertices.length = n ∧ (∃ r, ∀ x ∈ I.vertices, I.p x = r) ∧
      0 < B I ∧ (1 / (2 * 16384^3) : ℝ) * n * B I ^ 3 ≤ (Nat.log 2 n : ℝ) * P I ^ 3 := by
  intro n hn
  obtain ⟨k,c,hk,lo,hi,_,hh⟩ := Grid.gap_witness hn
  have hk1 : 1 ≤ k := by omega
  let I := grid n hk1 c
  let l := best I.vertices (expected I)
  have hl : l.Perm (List.range n) := best_perm I.vertices (expected I)
  obtain ⟨d, eq⟩ := relabel c (k := k) hl
  have hp : (k:ℝ)^n * P I = (Grid.trials k n (Grid.cost n d) : ℝ) := by
    refine (fixed_cost hk1 c l hl).trans ?_
    exact congrArg (Nat.cast : ℕ → ℝ) eq
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk1
  have kn : k ≤ n := by
    have h8 : 8 ≤ k^2 := by
      rw [Nat.pow_two]
      exact hk.trans (Nat.le_mul_of_pos_right _ hk1)
    have hb : 0 < Grid.bits n := Nat.zero_lt_succ _
    have : 8*k ≤ k^3*Grid.bits n := by
      rw [Nat.pow_succ k 2]
      exact (Nat.mul_le_mul_right k h8).trans (Nat.le_mul_of_pos_right _ hb)
    omega
  have positive : 0 < Grid.trials k n (Grid.cost n d) := by
    have h := Grid.fixed_lower d hk kn
    have h' : 0 < k^n*n := Nat.mul_pos (Nat.pow_pos hk1) (by omega)
    omega
  have bpos : 0 < B I := by
    have hp0 : 0 < (k:ℝ)^n * P I := hp ▸ Nat.cast_pos.mpr positive
    by_contra! h
    have hh' := (sandwich I).2.2
    have hn' : P I ≤ 0 := hh'.trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h)
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg hk'.le _) hn')) hp0
  have hkb : k * B I ≤ 16384 * P I := by
    have casts : (k:ℝ) * Grid.post n k c ≤
        16384 * (Grid.trials k n (Grid.cost n d) : ℝ) := by exact_mod_cast hh d
    apply le_of_mul_le_mul_left _ (pow_pos hk' n)
    calc
      (k:ℝ)^n * (k * B I) = k * (k^n * B I) := by ring
      _ ≤ k * (Grid.post n k c : ℝ) :=
        mul_le_mul_of_nonneg_left (adaptive_cost hk1 c n) hk'.le
      _ ≤ _ := casts.trans_eq (by rw [← hp]; ring)
  exact ⟨I, List.length_range, ⟨1 / k, fun _ _ => rfl⟩, bpos,
    scale n k (by omega) lo bpos.le hkb⟩

end Gap.Lower

/-- The full equal-probability lower bound for the real product model. -/
theorem Gap.lowerEqual : Gap.Model.LowerEqual :=
  ⟨1 / (2 * 16384^3), by norm_num, 16384, by decide, Gap.Lower.transfer (@Gap.Grid.reindex)⟩
