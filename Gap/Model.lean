import Gap.Route
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The product model and the precise verification target

A finite list without duplicates is the support. The ambient type may contain
additional unused vertices. Weights are real, including 0 and 1. The optimum
is obtained by a minimum over permutations even in the empty case.
-/

noncomputable section
namespace Gap
instance realCost : Cost ℝ where
  refl := le_refl
  trans := le_trans
  add := fun a b => add_le_add a b
  assoc := add_assoc
  comm := add_comm
  add_zero := add_zero

theorem copies_real (x : ℝ) (n : ℕ) : copies x n = n * x := by
  induction n with
  | zero => simp [copies]
  | succ k ih => rw [copies, ih, Nat.cast_succ]; ring

namespace Model
variable {V : Type}

structure Instance (V : Type) where
  D : Directed V ℝ
  vertices : List V
  nodup : vertices.Nodup
  p : V → ℝ
  pos : ∀ x, 0 ≤ p x
  le : ∀ x, p x ≤ 1

/-- Expectation over independent Bernoulli coordinates in l. -/
def mean (p : V → ℝ) : List V → (List V → ℝ) → ℝ
  | [], f => f []
  | x :: xs, f =>
    (1-p x) * mean p xs f + p x * mean p xs (fun ys => f (x::ys))

theorem mean_const (p : V → ℝ) (l : List V) (c : ℝ) :
    mean p l (fun _ => c) = c := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [mean, ih]; ring

theorem mean_mono (I : Instance V) (l : List V) {f g : List V → ℝ}
    (h : ∀ s, f s ≤ g s) : mean I.p l f ≤ mean I.p l g := by
  induction l generalizing f g with
  | nil => exact h []
  | cons x xs ih =>
    rw [mean, mean]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr (I.le x)))
      (mul_le_mul_of_nonneg_left (ih (f := fun s => f (x :: s))
         (g := fun s => g (x :: s)) (fun s => h _)) (I.pos x))

theorem mean_add (p : V → ℝ) (l : List V) (f g : List V → ℝ) :
    mean p l (fun s => f s + g s) = mean p l f + mean p l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [mean]
    rw [ih f g, ih (fun s => f (x :: s)) (fun s => g (x :: s))]
    ring

theorem mean_scale (p : V → ℝ) (l : List V) (c : ℝ) (f : List V → ℝ) :
    mean p l (fun s => c * f s) = c * mean p l f := by
  induction l generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [mean]
    rw [ih f, ih (fun s => f (x :: s))]
    ring

theorem mean_congr (p : V → ℝ) (l : List V) (f g : List V → ℝ)
    (h : ∀ s, s.Sublist l → f s = g s) : mean p l f = mean p l g := by
  induction l generalizing f g with
  | nil => exact h [] .slnil
  | cons x xs ih =>
    rw [mean, mean, ih f g (fun s hs => h s (.cons x hs))]
    rw [ih (fun s => f (x :: s)) (fun s => g (x :: s))
      (fun s hs => h (x :: s) (.cons₂ x hs))]

/-- Fixed-order restriction. -/
def onSample [DecidableEq V] (s l : List V) : List V := l.filter (fun v => decide (v ∈ s))

private theorem list_min {α : Type} (f : α → ℝ) (l : List α) (hne : l ≠ []) :
    ∃ t ∈ l, ∀ z ∈ l, f t ≤ f z := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    by_cases e : xs = []
    · subst xs; exact ⟨x, by simp, by simp⟩
    obtain ⟨y, hy, hg⟩ := ih e
    rcases le_total (f x) (f y) with h | h
    · refine ⟨x, by simp, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | ha
      · exact le_refl _
      · exact h.trans (hg z ha)
    · refine ⟨y, List.mem_cons_of_mem x hy, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | ha
      · exact h
      · exact hg z ha

theorem exists_order (l : List V) (f : List V → ℝ) :
    ∃ t, t.Perm l ∧ ∀ z, z.Perm l → f t ≤ f z := by
  have hm : l ∈ l.permutations := List.mem_permutations.mpr (.refl _)
  obtain ⟨t, ht, h⟩ := list_min f l.permutations (by intro e; rw [e] at hm; simp at hm)
  exact ⟨t, List.mem_permutations.mp ht, fun z hz => h z (List.mem_permutations.mpr hz)⟩

def best (l : List V) (f : List V → ℝ) := (exists_order l f).choose
def minCost (l : List V) (f : List V → ℝ) := f (best l f)

theorem best_perm (l : List V) (f : List V → ℝ) : (best l f).Perm l :=
  (exists_order l f).choose_spec.1

theorem min_le (l : List V) (f : List V → ℝ) (z : List V) (h : z.Perm l) :
    minCost l f ≤ f z := (exists_order l f).choose_spec.2 z h

variable [DecidableEq V]

def post (I : Instance V) (s : List V) :=
  minCost (onSample s I.vertices) (cycle I.D)

def expected (I : Instance V) (l : List V) :=
  mean I.p I.vertices (fun s => cycle I.D (onSample s l))

def P (I : Instance V) := minCost I.vertices (expected I)
def B (I : Instance V) := mean I.p I.vertices (post I)

theorem B_nonneg (I : Instance V) : 0 ≤ B I := by
  rw [← mean_const I.p I.vertices 0]
  exact mean_mono I I.vertices (fun _ => Route.cycle_nonneg _ _)

theorem B_le_order (I : Instance V) {l : List V} (h : l.Perm I.vertices) :
    B I ≤ expected I l := by
  apply mean_mono I I.vertices
  intro s
  exact min_le _ _ _ (h.filter _)

theorem order_le_nB (I : Instance V) {l : List V} (h : l.Perm I.vertices) :
    expected I l ≤ (I.vertices.length : ℝ) * B I := by
  unfold B
  rw [← mean_scale]
  apply mean_mono I I.vertices
  intro s
  have hp := best_perm (onSample s I.vertices) (cycle I.D)
  have eq := (h.filter (fun v => decide (v ∈ s))).trans hp.symm
  have aux := Route.realized_bound I.D (fun v => decide (v ∈ s)) _ eq
  rw [copies_real, h.length_eq] at aux
  exact aux

/-- Unconditional for all n and all real product instances, allowing B=0. -/
theorem sandwich (I : Instance V) :
    0 ≤ B I ∧ B I ≤ P I ∧ P I ≤ (I.vertices.length : ℝ) * B I := by
  have h := best_perm I.vertices (expected I)
  exact ⟨B_nonneg I, B_le_order I h, order_le_nB I h⟩

/-- No fictitious extra depot traversals are charged in the fixed order. -/
def depotCost (I : Instance V) (o : V) (l : List V) :=
  mean I.p I.vertices (fun s => walk I.D o (onSample s l) o)

theorem batches (I : Instance V) (o : V) (l r : List V) :
    depotCost I o (l ++ r) ≤ depotCost I o l + depotCost I o r := by
  unfold depotCost
  rw [← mean_add]
  exact mean_mono I I.vertices (fun _ => Route.depot_concat _ _ _ _ _)

/-- Explicit goal statements, deliberately definitions and NOT theorems.
Using floor(log₂ n) and cubing both sides eliminates radicals and gives
the same asymptotic target for n ≥ 2. -/
def Upper : Prop := ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
  ∀ (I : Instance ℕ), n₀ ≤ I.vertices.length → 0 < B I →
    (Nat.log 2 I.vertices.length : ℝ) * P I ^ 3 ≤
      C * I.vertices.length * B I ^ 3

def LowerEqual : Prop := ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
  ∀ n : ℕ, n₀ ≤ n → ∃ I : Instance ℕ,
    I.vertices.length = n ∧ (∃ r, ∀ x ∈ I.vertices, I.p x = r) ∧
    0 < B I ∧ c * n * B I ^ 3 ≤ (Nat.log 2 n : ℝ) * P I ^ 3

def Tight : Prop := Upper ∧ LowerEqual
end Model
end Gap
