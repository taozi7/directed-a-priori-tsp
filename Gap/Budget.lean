import Gap.Model
import Mathlib.Tactic.Positivity

/-!
# Finite dyadic accounting, with explicit constants

The two geometric sums bound the cost of concatenating batches.
The modules Dyadic and Bands apply the bounds to actual residual lists.
The reduction in Gap.Reduction handles the remaining customers.
-/
noncomputable section
namespace Gap.Budget
open Gap.Model
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
theorem depot_congr (I : Instance V) (l : List V) (o : V) (hp : I.p o = 1)
    (ho : o ∈ l) {f g : List V → ℝ} (h : ∀ s, o ∈ s → f s = g s) :
    mean I.p l f = mean I.p l g := by
  induction l generalizing f g with
  | nil => simp at ho
  | cons x xs ih =>
    rw [mean, mean]
    rcases List.mem_cons.mp ho with he | hx
    · subst x
      have a : (fun s => f (o :: s)) = fun s => g (o :: s) := by
        funext s
        exact h _ (by simp)
      rw [hp, a]; ring
    · rw [ih hx h, ih hx (f := fun s => f (x::s)) (g := fun s => g (x::s))
        (fun s hs => h _ (List.mem_cons_of_mem _ hs))]

theorem fixed_depot (I : Instance V) (o : V) (l : List V)
    (hp : I.p o = 1) (cov : (o :: l).Perm I.vertices) : P I ≤ depotCost I o l := by
  have mem : o ∈ I.vertices := cov.mem_iff.mp (by simp)
  refine le_trans (min_le I.vertices (expected I) _ cov) (le_of_eq ?_)
  apply depot_congr I I.vertices o hp mem
  intro s hs
  simp [onSample, hs, cycle]

def r : ℝ := 9 / 10

theorem rpos : 0 < r := by unfold r; norm_num

/-- Raise the comparison to the fifth power to avoid rounding exponents. -/
theorem decay {g : ℝ} (hg : 0 ≤ g) {j h : ℕ}
    (e : (2:ℝ)^(6*j+2*h) ≤ g^5) : (2:ℝ)^j ≤ g * r^(j+h) := by
  have hr := rpos
  have a : (1:ℝ) ≤ 2 * r^5 := by unfold r; norm_num
  have b : (1:ℝ) ≤ 2^2 * r^5 := by unfold r; norm_num
  have h1 : (1:ℝ) ≤ (2*r^5)^j * (2^2*r^5)^h :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ a) (one_le_pow₀ b)
  apply (pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ 2^j)
    (by positivity : 0 ≤ g * r^(j+h)) (by decide : (5:ℕ) ≠ 0)).mp
  calc
    ((2:ℝ)^j)^5 ≤ (2^j)^5 * ((2*r^5)^j * (2^2*r^5)^h) :=
      le_mul_of_one_le_right (by positivity) h1
    _ = 2^(6*j+2*h) * (r^(j+h))^5 := by
      rw [show 6*j+2*h = j*6+h*2 by omega, pow_add, pow_mul (2:ℝ) j,
        pow_mul (2:ℝ) h, pow_add r, mul_pow 2, mul_pow ((2:ℝ)^2),
        ← pow_mul (2:ℝ) 2, Nat.mul_comm 2 h, pow_mul (2:ℝ) h]
      ring
    _ ≤ g^5 * (r^(j+h))^5 := mul_le_mul_of_nonneg_right e (by positivity)
    _ = _ := (mul_pow ..).symm

/-- t plays the role of k²L and u of log(2g). The two numeric hypotheses
are the rounding estimate g ≤ 2(t/M)^(2/5) and the elementary log bound. -/
theorem overhead {g t u M : ℝ} (ht : 0 < t)
    (rounded : M^2*g^5 ≤ 32*t^2) (logarithm : u^2 ≤ 4*g) :
    M*g^2*u ≤ 12*t := by
  have h1 := mul_le_mul_of_nonneg_left logarithm (sq_nonneg (M*g^2))
  have h2 : (M*g^2*u)^2 ≤ (12*t)^2 := by
    nlinarith only [h1, rounded, sq_nonneg t]
  by_contra! h
  exact (not_lt.mpr h2) (pow_lt_pow_left₀ h (by positivity) (by decide))

structure Call (V : Type) where
  clients : List V
  M : ℝ
  g : ℝ
  removed : ℝ
  t : ℝ
  u : ℝ

/-- A single successful batch in cell (j,h) of the global summation.
m is the upper endpoint of its mass interval. A absorbs the constant 2/c. -/
structure Good (I : Instance V) (o : V) (A β T m : ℝ) (j h : ℕ)
    (z : Call V) : Prop where
  large : m ≤ 2*z.M
  gain : 0 ≤ z.g
  lower : (2:ℝ)^(6*j+2*h) ≤ z.g^5
  positive : 0 < z.t
  rounded : z.M^2*z.g^5 ≤ 32*z.t^2
  logBound : z.u^2 ≤ 4*z.g
  progress : z.M*z.g ≤ A*T*2^j*z.removed
  price : depotCost I o z.clients * z.t ≤ β*(z.t + z.M*z.g^2*z.u)

def removed : List (Call V) → ℝ
  | [] => 0
  | z :: zs => z.removed + removed zs

theorem per_call {I : Instance V} {o : V} {A β T m : ℝ}
    {j h : ℕ} {z : Call V} (v : Good I o A β T m j h z)
    (hb : 0 ≤ β) (hm : 0 < m) :
    depotCost I o z.clients * m ≤ 26 * β * A * T * r^(j+h) * z.removed := by
  have price : depotCost I o z.clients ≤ 13 * β := by
    apply le_of_mul_le_mul_right _ v.positive
    have hh := mul_le_mul_of_nonneg_left (overhead v.positive v.rounded v.logBound) hb
    linarith only [v.price, hh]
  have rate : m ≤ 2*A*T*r^(j+h)*z.removed := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^j by positivity)
    have hr := rpos
    calc
      m * 2^j ≤ m * (z.g*r^(j+h)) :=
        mul_le_mul_of_nonneg_left (decay v.gain v.lower) hm.le
      _ = m * z.g * r^(j+h) := by ring
      _ ≤ (2 * z.M) * z.g * r^(j+h) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right v.large v.gain) (by positivity)
      _ = (2*r^(j+h)) * (z.M*z.g) := by ring
      _ ≤ (2*r^(j+h)) * (A*T*2^j*z.removed) :=
        mul_le_mul_of_nonneg_left v.progress (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right price hm.le).trans
    ((mul_le_mul_of_nonneg_left rate (by positivity : 0 ≤ 13*β)).trans_eq (by ring))

theorem layer (I : Instance V) (o : V) {A β T m : ℝ} {j h : ℕ}
    (ha : 0 ≤ A) (hb : 0 ≤ β) (ht : 0 ≤ T) (hm : 0 < m)
    (zs : List (Call V)) (good : ∀ z ∈ zs, Good I o A β T m j h z)
    (budget : removed zs ≤ m) :
    depotCost I o (zs.flatMap Call.clients) ≤ 26 * β * A * T * r^(j+h) := by
  have hr := rpos
  have hmain : depotCost I o (zs.flatMap Call.clients) * m ≤
      26 * β * A * T * r^(j+h) * removed zs := by
    clear budget
    induction zs with
    | nil =>
      simp [depotCost, onSample, walk, I.D.self, mean_const, removed]
    | cons z zs ih =>
      have aux := per_call (good z (by simp)) hb hm
      have rest := ih (fun y hy => good y (List.mem_cons_of_mem _ hy))
      rw [List.flatMap_cons, removed, mul_add]
      refine (mul_le_mul_of_nonneg_right (batches I o _ _) hm.le).trans ?_
      rw [add_mul]
      exact add_le_add aux rest
  exact le_of_mul_le_mul_right
    (hmain.trans (mul_le_mul_of_nonneg_left budget (by positivity))) hm

def join (f : ℕ → List V) : ℕ → List V
  | 0 => []
  | n+1 => join f n ++ f n

theorem sum_geometric (I : Instance V) (o : V) (f : ℕ → List V)
    (n : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i < n, depotCost I o (f i) ≤ a * r^i) :
    depotCost I o (join f n) ≤ 10 * a := by
  have bound : depotCost I o (join f n) ≤ 10 * a * (1-r^n) := by
    induction n with
    | zero => simp [join, depotCost, onSample, walk, I.D.self, mean_const]
    | succ k ih =>
      rw [join]
      refine (batches I o _ _).trans ((add_le_add (ih fun i hi => h i (by omega))
        (h k (by omega))).trans_eq ?_)
      rw [pow_succ]
      unfold r
      ring
  have hr := rpos
  exact bound.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

/-- Finite cover certificate. All lists, membership and prices are with
respect to one concrete instance and are fixed before the service sample. -/
structure Cover (I : Instance V) (A β T : ℝ) where
  o : V
  hp : I.p o = 1
  J : ℕ
  H : ℕ
  m : ℕ → ℕ → ℝ
  zs : ℕ → ℕ → List (Call V)
  other : List V
  pos : ∀ j < J, ∀ h < H, 0 < m j h
  good : ∀ j < J, ∀ h < H, ∀ z ∈ zs j h, Good I o A β T (m j h) j h z
  budget : ∀ j < J, ∀ h < H, removed (zs j h) ≤ m j h
  remainder : depotCost I o other ≤ β * T
  complete : (o :: (join (fun j => join (fun h =>
    (zs j h).flatMap Call.clients) H) J ++ other)).Perm I.vertices

theorem from_cover {I : Instance V} {A β T : ℝ} (w : Cover I A β T)
    (ha : 0 ≤ A) (hb : 0 ≤ β) (ht : 0 ≤ T) :
    P I ≤ (2600 * β * A + β) * T := by
  let f := fun j h => (w.zs j h).flatMap Call.clients
  have hr := rpos
  have bnd (j : ℕ) (hj : j < w.J) :
      depotCost I w.o (join (f j) w.H) ≤ 10 * (26*β*A*T) * r^j := by
    rw [mul_assoc 10]
    apply sum_geometric I w.o _ _ (by positivity)
    intro h hh
    have lay := layer I w.o ha hb ht (w.pos j hj h hh) (w.zs j h)
      (w.good j hj h hh) (w.budget j hj h hh)
    rw [pow_add, ← mul_assoc] at lay
    exact lay
  have cost := sum_geometric I w.o (fun j => join (f j) w.H) w.J
    (by positivity : 0 ≤ 10*(26*β*A*T)) bnd
  refine (fixed_depot I w.o _ w.hp w.complete).trans ((batches I w.o _ _).trans ?_)
  exact (add_le_add cost w.remainder).trans_eq (by ring)
end Gap.Budget
