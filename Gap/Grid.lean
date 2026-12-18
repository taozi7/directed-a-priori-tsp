import Std

/-!
# The rectangular cyclic grid (§2)

Vertices are numbered by their positions in an arbitrary linearization of
the fixed order. Thus the lower bound must hold uniformly in the map
assigning grid columns to positions.

* `pair_bound` proves Lemma 2.2, summing both orientations.
* `fixed_lower` proves the first claim of Proposition 2.3 by exact counting.
* `post_bound` proves a quantitative version of Lemma 2.1. The route
  `adaptive` is an actual permutation of the active customers.
* `gap_witness` combines the estimates for every n ≥ 16384. The choice of
  aspect ratio uses the binary length of n in place of a real logarithm.
* `cost_eq_cycle` and `reindex` connect the block proof to arbitrary lists of
  customer labels, with an explicit proof of exchangeability.

All expectations in this file are multiplied by k^n. This common factor
keeps the proof over natural numbers, using only Lean's standard library.
-/

namespace Gap.Grid

variable {C : Nat}

/-- Positive forward displacement, including a full turn between distinct
vertices in the same column. -/
def dist (c : Nat → Fin C) (x y : Nat) : Nat :=
  if x = y then 0 else if (c x).val < (c y).val then (c y).val - (c x).val
  else C + (c y).val - (c x).val

@[simp] theorem dist_self (c : Nat → Fin C) (x : Nat) : dist c x x = 0 := by
  simp [dist]

theorem dist_same (c : Nat → Fin C) {x y : Nat} (h : x ≠ y) (hc : c x = c y) :
    dist c x y = C := by
  simp [dist, h, hc]

theorem dist_pos (c : Nat → Fin C) {x y : Nat} (h : x ≠ y) :
    0 < dist c x y := by
  unfold dist
  split
  · contradiction
  split <;> omega

theorem dist_triangle (c : Nat → Fin C) (x y z : Nat) :
    dist c x z ≤ dist c x y + dist c y z := by
  by_cases h : x = y
  · simp [h]
  by_cases g : y = z
  · simp [g]
  by_cases f : x = z
  · simp [f]
  simp only [dist, if_neg h, if_neg g, if_neg f]
  split <;> split <;> split <;> omega

theorem col_right (c : Nat → Fin C) {x y z : Nat}
    (h : dist c x y = dist c x z) : c y = c z := by
  by_cases e : x = y
  · subst y
    apply Classical.byContradiction
    intro g
    have hu := dist_pos c (fun he : x = z => g (he ▸ rfl))
    rw [dist_self] at h
    omega
  by_cases f : x = z
  · subst z
    have hu := dist_pos c e
    rw [dist_self] at h
    omega
  simp only [dist, if_neg e, if_neg f] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

theorem col_left (c : Nat → Fin C) {x y z : Nat}
    (h : dist c y x = dist c z x) : c y = c z := by
  by_cases e : y = x
  · subst y
    apply Classical.byContradiction
    intro g
    have hu := dist_pos c (fun he : z = x => g (he ▸ rfl))
    rw [dist_self] at h
    omega
  by_cases f : z = x
  · subst z
    have hu := dist_pos c e
    rw [dist_self] at h
    omega
  simp only [dist, if_neg e, if_neg f] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

/- We work with sums of natural numbers. This permits exact counting
   probabilities below, using k^n equally likely activation strings. -/

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_const (n t : Nat) : total n (fun _ => t) = n * t := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, total, total]; omega

theorem total_mul (n : Nat) (f : Nat → Nat) (a : Nat) :
    total n (fun i => f i * a) = total n f * a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, total, Nat.add_mul]

theorem mul_total (n : Nat) (f : Nat → Nat) (a : Nat) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, total, Nat.mul_add]

theorem total_comm (n m : Nat) (f : Nat → Nat → Nat) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total, total_const]
  | succ n ih =>
    simp only [total, ih, total_add]

theorem total_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total, total]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem le_total {n i : Nat} (f : Nat → Nat) (hi : i < n) :
    f i ≤ total n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases e : i = n
    · subst i; omega
    have := ih (by omega)
    omega

theorem total_slice {n a b : Nat} (f : Nat → Nat) (h : a + b ≤ n) :
    total b (fun x => f (a + x)) ≤ total n f := by
  have hs : total (a+b) f = total a f + total b (fun x => f (a + x)) := by
    induction b with
    | zero => simp [total]
    | succ b ih =>
      rw [Nat.add_succ, total, ih (by omega), total, Nat.add_assoc]
  have ht : ∀ m, a+b ≤ m → total (a+b) f ≤ total m f := by
    intro m h'
    induction h' with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [total]; omega
  have := ht n h
  omega

noncomputable section
open scoped Classical

def tick (p : Prop) : Nat := if p then 1 else 0

@[simp] theorem tick_yes {p : Prop} (h : p) : tick p = 1 := by simp [tick, h]
@[simp] theorem tick_no {p : Prop} (h : ¬p) : tick p = 0 := by simp [tick, h]

theorem unique_tick (n : Nat) (p : Nat → Prop)
    (hu : ∀ x y, x < n → y < n → p x → p y → x = y) :
    total n (fun x => tick (p x)) ≤ 1 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    by_cases h : p n
    · have hz : total n (fun x => tick (p x)) ≤ total n (fun _ => 0) := by
        apply total_le
        intro x hx
        have hn : ¬p x := fun hp => Nat.ne_of_lt hx (hu x n (by omega) (by omega) hp h)
        rw [tick_no hn]; omega
      rw [total_const, Nat.mul_zero] at hz
      rw [tick_yes h]
      omega
    · rw [tick_no h, Nat.add_zero]
      exact ih (fun x y hx hy => hu x y (by omega) (by omega))

/-! ## The pair lemma -/

/-- Pigeonhole bound for distinct short distances. -/
theorem short_count (k r : Nat) (p : Nat → Prop) (g : Nat → Nat)
    (inj : ∀ x y, x < k → y < k → p x → p y → g x = g y → x = y) :
    total k (fun x => tick (p x ∧ g x < r)) ≤ r := by
  let f := fun x b => tick (p x ∧ g x = b)
  have hu : total k (fun x => tick (p x ∧ g x < r)) ≤ total k (fun x => total r (f x)) := by
    apply total_le
    intro x _
    by_cases h : p x ∧ g x < r
    · have h' := le_total (f x) h.2
      unfold f at *
      rw [tick_yes h, tick_yes (show p x ∧ g x = g x from ⟨h.1, rfl⟩)] at *
      exact h'
    · rw [tick_no h]; omega
  rw [total_comm] at hu
  have hv : total r (fun b => total k (fun x => f x b)) ≤ total r (fun _ => 1) := by
    apply total_le
    intro b _
    exact unique_tick k (fun x => p x ∧ g x = b) (fun x y hx hy px py =>
      inj x y hx hy px.1 py.1 (px.2.trans py.2.symm))
  rw [total_const, Nat.mul_one] at hv
  exact Nat.le_trans hu hv

/-- Each repeated-column vertex has a partner at distance k².
For a singleton column, short forward and reverse distances determine
its unique vertex. The sum below counts each unordered pair twice. -/
theorem pair_bound {k : Nat} (hk : 8 ≤ k) (c : Nat → Fin (k^2)) :
    k^3 ≤ 32 * total k (fun x => total k (fun y => min (dist c x y) (dist c y x))) := by
  let solo := fun y => ∀ z, z < k → c y = c z → y = z
  let bad := fun y => tick (¬ solo y)
  let b := total k bad
  let r := k / 8
  let w := fun x y => min (dist c x y) (dist c y x)
  let row := fun x => total k (w x)
  change k^3 ≤ 32 * total k row
  -- Either one quarter of the vertices have a partner, or every row
  -- has many singleton columns at distance at least r in both directions.
  by_cases many : k ≤ 4 * b
  · have high : total k (fun x => bad x * k^2) ≤ total k row := by
      apply total_le
      intro x _
      by_cases hs : solo x
      · simp [bad, tick, hs]
      · have hz : ∃ z, z < k ∧ c x = c z ∧ x ≠ z := by
          apply Classical.byContradiction
          intro h
          exact hs (fun z hz he => Classical.byContradiction (fun hn => h ⟨z,hz,he,hn⟩))
        obtain ⟨z, hz, he, hn⟩ := hz
        have hw := le_total (w x) hz
        have heq : w x z = k^2 := by
          simp [w, dist_same c hn he, dist_same c (Ne.symm hn) he.symm]
        rw [heq] at hw
        simpa [bad, tick, hs, row] using hw
    rw [total_mul] at high
    have hm := Nat.mul_le_mul_right (k^2) many
    rw [Nat.mul_assoc] at hm
    rw [Nat.pow_succ, Nat.mul_comm]
    change b * k^2 ≤ total k row at high
    omega
  · have hr : k ≤ 16 * r := by unfold r; omega
    have hs : (b + (r + r)) * 2 ≤ k := by unfold r; omega
    have hrow : total k (fun _ => k^2) ≤ total k (fun x => 32 * row x) := by
      apply total_le
      intro x _
      let f := fun y => tick (solo y ∧ dist c x y < r)
      let g := fun y => tick (solo y ∧ dist c y x < r)
      have hf : total k f ≤ r := short_count k r solo (dist c x)
        (fun _ z _ hz ha _ h => ha z hz (col_right c h))
      have hg : total k g ≤ r := short_count k r solo (fun y => dist c y x)
        (fun _ z _ hz ha _ h => ha z hz (col_left c h))
      have hh : total k (fun _ => r) ≤
          total k (fun y => w x y + (bad y + (f y + g y)) * r) := by
        apply total_le
        intro y _
        by_cases hy : solo y
        · by_cases h₁ : dist c x y < r
          · have he : f y = 1 := tick_yes ⟨hy, h₁⟩
            rw [he, Nat.add_mul, Nat.add_mul, Nat.one_mul]
            omega
          by_cases h₂ : dist c y x < r
          · have he : g y = 1 := tick_yes ⟨hy, h₂⟩
            rw [he, Nat.add_mul, Nat.add_mul, Nat.one_mul]
            omega
          unfold w
          omega
        · have he : bad y = 1 := tick_yes hy
          rw [he, Nat.add_mul, Nat.one_mul]
          omega
      rw [total_const, total_add, total_mul, total_add, total_add] at hh
      change k*r ≤ row x + (b + (total k f + total k g)) * r at hh
      have ha := Nat.mul_le_mul_right r (show (b + (total k f + total k g)) * 2 ≤ k by omega)
      rw [Nat.mul_right_comm] at ha
      have hb := Nat.mul_le_mul_left k hr
      rw [Nat.mul_left_comm] at hb
      rw [Nat.pow_two]
      omega
    rw [total_const, mul_total] at hrow
    rw [Nat.pow_succ, Nat.mul_comm]
    exact hrow

/-! ## Independent activation and consecutive pairs -/

/-- The indicator vector of one realization. Only positions below n count. -/
abbrev Active := Nat → Bool

def put (a : Active) (n : Nat) (v : Bool) : Active :=
  fun i => if i = n then v else a i

/-- Unnormalized expectation under the product law p = 1/k. At every
position exactly one outcome activates and the other k−1 do not.
The normalizing denominator is k^n. -/
def trials (k : Nat) : Nat → (Active → Nat) → Nat
  | 0, f => f (fun _ => false)
  | n+1, f => trials k n (fun a => f (put a n true)) +
      (k-1) * trials k n (fun a => f (put a n false))

theorem trials_const {k : Nat} (hk : 1 ≤ k) (n d : Nat) :
    trials k n (fun _ => d) = k^n * d := by
  induction n with
  | zero => simp [trials]
  | succ n ih =>
    rw [trials, ih, Nat.pow_succ, Nat.mul_comm (k^n) k, Nat.mul_assoc]
    conv => lhs; lhs; rw [← Nat.one_mul (k^n * d)]
    rw [← Nat.add_mul, Nat.add_sub_of_le hk]

theorem trials_scale (k n d : Nat) (f : Active → Nat) :
    trials k n (fun a => f a * d) = trials k n f * d := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [trials, trials, ih (fun a => f (put a n true)), ih (fun a => f (put a n false)),
      Nat.add_mul, Nat.mul_assoc]

theorem trials_le {k n : Nat} {f g : Active → Nat} (h : ∀ a, f a ≤ g a) :
    trials k n f ≤ trials k n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [trials, trials]
    exact Nat.add_le_add (ih (fun a => h (put a n true)))
      (Nat.mul_le_mul_left _ (ih (fun a => h (put a n false))))

theorem trials_total (k n m : Nat) (f : Active → Nat → Nat) :
    trials k n (fun a => total m (f a)) = total m (fun i => trials k n (fun a => f a i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [trials, ih (fun a => f (put a n true)), ih (fun a => f (put a n false)),
      total_add, mul_total]

/-- A cylinder event prescribes activation bits q on the set p. -/
def matchesBits (n : Nat) (p q : Nat → Prop) (a : Active) : Prop :=
  ∀ i, i < n → p i → (a i = true ↔ q i)

theorem matches_succ (n : Nat) (p q : Nat → Prop) (a : Active) (v : Bool) :
    matchesBits (n+1) p q (put a n v) ↔
    matchesBits n p q a ∧ (p n → (v = true ↔ q n)) := by
  constructor
  · intro h
    constructor
    · intro i hi hp
      simpa [put, Nat.ne_of_lt hi] using h i (by omega) hp
    · intro hp
      simpa [put] using h n (by omega) hp
  · rintro ⟨h,g⟩ i hi hp
    by_cases e : i = n
    · subst i
      simpa [put] using g hp
    · simpa [put, e] using h i (by omega) hp

theorem cylinder {k : Nat} (hk : 1 ≤ k) (n : Nat) (p q : Nat → Prop) :
    trials k n (fun a => tick (matchesBits n p q a)) *
      k^(total n (fun i => tick (p i))) =
    k^n * (k-1)^(total n (fun i => tick (p i ∧ ¬q i))) := by
  induction n with
  | zero => simp [trials, total, matchesBits, tick]
  | succ n ih =>
    rw [trials, total, total, Nat.pow_succ]
    have hz : trials k n (fun _ => 0) = 0 := by rw [trials_const hk, Nat.mul_zero]
    by_cases hp : p n
    · by_cases hq : q n
      · simp only [matches_succ, hp, hq, true_implies, iff_true, true_iff, and_true, Bool.false_eq_true,
          and_false, not_true, tick_yes (show True from trivial), tick_no (show ¬False from id),
          hz, Nat.mul_zero, Nat.add_zero, Nat.pow_succ]
        rw [← Nat.mul_assoc, ih]
        ac_rfl
      · simp only [matches_succ, hp, hq, true_implies, iff_true, true_iff, and_true, Bool.false_eq_true,
          iff_false, and_false, not_false_eq_true, not_true, tick_yes (show True from trivial),
          tick_no (show ¬False from id), hz, Nat.mul_zero, Nat.zero_add, Nat.pow_succ]
        rw [← Nat.mul_assoc, Nat.mul_assoc (k-1), ih]
        ac_rfl
    · simp only [matches_succ, hp, false_implies, and_true, false_and,
        tick_no (show ¬False from id), Nat.add_zero]
      rw [Nat.add_mul, Nat.mul_assoc (k-1), ih]
      conv => lhs; lhs; rw [← Nat.one_mul (k^n * _)]
      rw [← Nat.add_mul, Nat.add_sub_of_le hk]
      ac_rfl

theorem half_inactive {k t : Nat} (hk : 1 ≤ k) (ht : 2*t ≤ k) :
    k^t ≤ 2 * (k-1)^t := by
  have aux : ∀ m, k * k^m ≤ k * (k-1)^m + m * k^m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmul := Nat.mul_le_mul_right (k-1) ih
      rw [Nat.add_mul, Nat.mul_assoc k ((k-1)^m)] at hmul
      have htail := Nat.mul_le_mul_left (m * k^m) (show k-1 ≤ k by omega)
      have he : k * k^m * (k-1) + k * k^m = k * k^m * k := by
        rw [← Nat.mul_succ, show (k-1).succ = k by omega]
      rw [Nat.pow_succ, Nat.pow_succ, Nat.succ_mul, ← Nat.mul_assoc k (k^m),
        ← Nat.mul_assoc m, Nat.mul_comm (k^m) k]
      omega
  have h := aux t
  have hmul := Nat.mul_le_mul_right (k^t) ht
  rw [Nat.mul_assoc] at hmul
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [Nat.mul_left_comm k 2]
  omega

/-- The required constant lower bound for the inactive middle.
Divide into two pieces and use Bernoulli's inequality on each. -/
theorem quarter_inactive {k t : Nat} (hk : 1 ≤ k) (ht : t < k) :
    k^t ≤ 4 * (k-1)^t := by
  have ha := half_inactive hk (show 2*(t/2) ≤ k by omega)
  have hb := half_inactive hk (show 2*(t-t/2) ≤ k by omega)
  have h := Nat.mul_le_mul ha hb
  rw [← Nat.pow_add, Nat.mul_mul_mul_comm, ← Nat.pow_add,
    Nat.add_sub_of_le (show t/2 ≤ t by omega)] at h
  exact h

theorem total_prefix {n b : Nat} (hb : b ≤ n) :
    total n (fun x => tick (x < b)) = b := by
  induction n with
  | zero => simp [total]; omega
  | succ n ih =>
    rw [total]
    by_cases e : b = n+1
    · subst b
      have h : total n (fun x => tick (x < n+1)) = total n (fun _ => 1) := by
        apply Nat.le_antisymm <;> apply total_le <;> intro x hx <;>
          rw [tick_yes (show x < n+1 by omega)] <;> omega
      rw [h, total_const, tick_yes (Nat.lt_succ_self n), Nat.mul_one]
    · rw [ih (by omega), tick_no (show ¬n < b by omega), Nat.add_zero]

theorem total_interval {n a b : Nat} (hab : a ≤ b) (hb : b ≤ n) :
    total n (fun x => tick (a ≤ x ∧ x < b)) = b - a := by
  have h : total n (fun x => tick (x<a) + tick (a≤x ∧ x<b)) =
      total n (fun x => tick (x<b)) := by
    apply congrArg (total n)
    funext x
    unfold tick
    split <;> split <;> split <;> omega
  rw [total_add, total_prefix (show a ≤ n by omega), total_prefix hb] at h
  omega

/-- Consecutive active positions in the cyclic order, including the
closing arc. The zero-cost cases have no arcs. -/
def edge (n : Nat) (a : Active) (i j : Nat) : Prop :=
  i ≠ j ∧ a i = true ∧ a j = true ∧
  ∀ x, x < n → (if i < j then i < x ∧ x < j else i < x ∨ x < j) → a x ≠ true

def arc (n : Nat) (c : Nat → Fin C) (a : Active) (i j : Nat) : Nat :=
  tick (edge n a i j) * dist c i j

def cost (n : Nat) (c : Nat → Fin C) (a : Active) : Nat :=
  total n (fun i => total n (arc n c a i))

theorem edge_prob {n k i j : Nat} (hk : 1 ≤ k) (hij : i < j) (hj : j < n)
    (hnear : j < i + k) :
    k^n ≤ 4 * k^2 * trials k n (fun a => tick (edge n a i j)) := by
  let p := fun x => i ≤ x ∧ x < j+1
  let q := fun x => x = i ∨ x = j
  have h := cylinder hk n p q
  have he : (fun x => tick (p x ∧ ¬q x)) = (fun x => tick (i+1 ≤ x ∧ x < j)) := by
    funext x
    apply congrArg tick
    unfold p q
    apply propext
    omega
  have hp : total n (fun x => tick (p x)) = j+1-i :=
    total_interval (by omega) hj
  let t := j-(i+1)
  rw [he, hp, total_interval hij (show j ≤ n by omega), show j+1-i = 2+t by unfold t; omega,
    Nat.pow_add, ← Nat.mul_assoc] at h
  have hsub : trials k n (fun a => tick (matchesBits n p q a)) ≤
      trials k n (fun a => tick (edge n a i j)) := by
    apply trials_le
    intro a
    by_cases ha : matchesBits n p q a
    · have e : edge n a i j := by
        refine ⟨by omega, (ha i (by omega) ⟨by omega, by omega⟩).2 (.inl rfl),
          (ha j hj ⟨by omega, by omega⟩).2 (.inr rfl), ?_⟩
        intro x _ hx hactive
        rw [if_pos hij] at hx
        have hq := (ha x (by omega) ⟨by omega, by omega⟩).1 hactive
        unfold q at hq
        omega
      rw [tick_yes ha, tick_yes e]; omega
    · rw [tick_no ha]; omega
  have hq := quarter_inactive hk (show t < k by unfold t; omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := t) hk)
  calc
    _ ≤ k^n * (4 * (k-1)^t) := Nat.mul_le_mul_left _ hq
    _ = 4 * (trials k n (fun a => tick (matchesBits n p q a)) * k^2 * k^t) := by
      rw [h, Nat.mul_left_comm]
    _ = 4 * k^2 * trials k n (fun a => tick (matchesBits n p q a)) * k^t := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsub)

/-! ## Charging disjoint blocks in the fixed order -/

def arcSum (n k : Nat) (c : Nat → Fin C) (i j : Nat) :=
  trials k n (fun a => arc n c a i j)

theorem arc_bound {n k i j : Nat} (c : Nat → Fin C) (hk : 1 ≤ k) (hij : i < j)
    (hj : j < n) (hnear : j < i + k) :
    k^n * dist c i j ≤ 4 * k^2 * arcSum n k c i j := by
  unfold arcSum arc
  rw [trials_scale, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (edge_prob hk hij hj hnear)

theorem dist_shift (c : Nat → Fin C) (a x y : Nat) :
    dist (fun z => c (a + z)) x y = dist c (a + x) (a + y) := by simp [dist]

/-- One full block pays at least k/256 in expectation. Only ordered
pairs whose two endpoints lie inside the block enter the right side. -/
theorem block_bound {n k a : Nat} (c : Nat → Fin (k^2)) (hk : 8 ≤ k) (ha : a+k ≤ n) :
    k^n * k ≤ 256 * total k (fun x => total k (fun y => arcSum n k c (a+x) (a+y))) := by
  let w := fun x y => min (dist c (a+x) (a+y)) (dist c (a+y) (a+x))
  let s := fun x y => arcSum n k c (a+x) (a+y)
  have hpair : k^3 ≤ 32 * total k (fun x => total k (w x)) := by
    simpa only [dist_shift, w] using pair_bound hk (fun z => c (a+z))
  have htop : total k (fun x => total k (fun y => k^n * w x y)) ≤
      total k (fun x => total k (fun y => 4 * k^2 * (s x y + s y x))) := by
    apply total_le
    intro x hx
    apply total_le
    intro y hy
    rw [Nat.mul_add]
    by_cases e : x = y
    · subst y
      simp [w]
    by_cases h : x < y
    · have hh := arc_bound (n := n) (k := k) (i := a+x) (j := a+y) c
        (by omega) (by omega) (by omega) (by omega)
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))
        (Nat.le_trans hh (Nat.le_add_right _ _))
    · have hh := arc_bound (n := n) (k := k) (i := a+y) (j := a+x) c
        (by omega) (by omega) (by omega) (by omega)
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
        (Nat.le_trans hh (Nat.le_add_left _ _))
  simp only [mul_total, total_add] at htop
  rw [← total_comm k k s, ← Nat.two_mul] at htop
  have hh := Nat.le_trans (Nat.mul_le_mul_left (k^n) hpair)
    (by rw [Nat.mul_left_comm (k^n) 32]; exact Nat.mul_le_mul_left 32 htop)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) (show k>0 by omega))
  calc
    _ = k^n * k^3 := by rw [Nat.pow_succ k 2]; ac_rfl
    _ ≤ _ := hh
    _ = _ := by
      change _ = k^2 * ((32 * 4 * 2) * total k (fun x => total k (s x)))
      ac_rfl

theorem total_split (a b : Nat) (f : Nat → Nat) :
    total (a+b) f = total a f + total b (fun x => f (a+x)) := by
  induction b with
  | zero => simp [total]
  | succ b ih => rw [Nat.add_succ, total, ih, total, Nat.add_assoc]

theorem block_sum {n k : Nat} (c : Nat → Fin (k^2)) (hk : 8 ≤ k) (q : Nat) (hq : q*k ≤ n) :
    k^n * (q*k) ≤ 256 * total (q*k) (fun i => total n (arcSum n k c i)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul] at hq ⊢
    rw [Nat.mul_add, total_split, Nat.mul_add]
    apply Nat.add_le_add (ih (by omega))
    apply Nat.le_trans (block_bound c hk hq)
    apply Nat.mul_le_mul_left
    apply total_le
    intro x _
    exact total_slice _ hq

/-- Proposition 2.3, the fixed-order assertion. Dividing through by
k^n gives E[cost] ≥ n/512, uniformly in the entire column sequence c. -/
theorem fixed_lower {n k : Nat} (c : Nat → Fin (k^2)) (hk : 8 ≤ k) (hn : k ≤ n) :
    k^n * n ≤ 512 * trials k n (cost n c) := by
  let q := n / k
  have hq : q*k ≤ n := Nat.div_mul_le_self n k
  have hrem := Nat.div_add_mod n k
  rw [Nat.mul_comm] at hrem
  have hm := Nat.mod_lt n (show 0 < k by omega)
  have hkeep : n ≤ 2 * (q*k) := by
    by_cases hz : q = 0
    · change q*k + n%k = n at hrem
      rw [hz, Nat.zero_mul] at hrem
      omega
    have hpos := Nat.mul_le_mul_right k (Nat.pos_of_ne_zero hz)
    rw [Nat.one_mul] at hpos
    unfold q at *
    omega
  have ht : total (q*k) (fun i => total n (arcSum n k c i)) ≤
      total n (fun i => total n (arcSum n k c i)) := by
    simpa using total_slice (fun i => total n (arcSum n k c i))
      (a := 0) (b := q*k) (n := n) (by omega)
  have hh := block_sum c hk q hq
  have hmul := Nat.mul_le_mul_left (k^n) hkeep
  rw [Nat.mul_left_comm (k^n) 2] at hmul
  have he : trials k n (cost n c) = total n (fun i => total n (arcSum n k c i)) := by
    unfold cost arcSum
    rw [trials_total]
    simp only [trials_total]
  rw [he]
  omega

/-! ## The expected maximum column load -/

def load (n : Nat) (p : Nat → Prop) (a : Active) : Nat :=
  total n (fun i => tick (p i ∧ a i = true))

theorem load_succ (n : Nat) (p : Nat → Prop) (a : Active) (v : Bool) :
    load (n+1) p (put a n v) = load n p a + tick (p n ∧ v = true) := by
  unfold load
  rw [total]
  rw [show put a n v n = v by simp [put]]
  apply congrArg (fun t => t + tick (p n ∧ v = true))
  apply Nat.le_antisymm <;> apply total_le <;> intro x hx <;> simp [put, Nat.ne_of_lt hx]

/-- Exact base-two exponential moment of the load of an arbitrary set. -/
theorem load_moment {k : Nat} (hk : 1 ≤ k) (n : Nat) (p : Nat → Prop) :
    trials k n (fun a => 2^(load n p a)) * k^(total n (fun x => tick (p x))) =
    k^n * (k+1)^(total n (fun x => tick (p x))) := by
  induction n with
  | zero => simp [trials, load, total]
  | succ n ih =>
    rw [trials, total, Nat.pow_succ]
    by_cases hp : p n
    · simp only [load_succ, hp, Bool.false_eq_true, true_and,
        tick_yes (show True from trivial), tick_no (show ¬False from id),
        Nat.add_zero, Nat.pow_succ, trials_scale]
      rw [Nat.mul_comm _ 2, ← Nat.add_mul, show 2+(k-1) = k+1 by omega,
        ← Nat.mul_assoc, Nat.mul_assoc (k+1), ih]
      ac_rfl
    · simp only [load_succ, hp, false_and, tick_no (show ¬False from id), Nat.add_zero]
      conv => lhs; lhs; lhs; rw [← Nat.one_mul (trials k n _)]
      rw [← Nat.add_mul, Nat.add_sub_of_le hk, Nat.mul_assoc k, ih]
      ac_rfl

theorem growth_bound {k r l : Nat} (hr : r ≤ k*l) :
    (k+1)^r ≤ 4^l * k^r := by
  have h := quarter_inactive (k := k+1) (t := k) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at h
  have hpow := Nat.pow_le_pow_left h l
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at hpow
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := k+1) (n := k*l-r) (by omega))
  rw [← Nat.pow_add, Nat.add_sub_of_le hr, Nat.mul_assoc]
  apply Nat.le_trans hpow
  apply Nat.mul_le_mul_left
  calc
    k^(k*l) = k^r * k^(k*l-r) := by rw [← Nat.pow_add, Nat.add_sub_of_le hr]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

def peak : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => max (peak n f) (f n)

theorem le_peak {C i : Nat} (f : Nat → Nat) (hi : i < C) : f i ≤ peak C f := by
  induction C with
  | zero => omega
  | succ C ih =>
    rw [peak]
    by_cases e : i = C
    · subst i; omega
    have := ih (by omega)
    omega

theorem peak_attained {C : Nat} (hC : 0 < C) (f : Nat → Nat) :
    ∃ i, i < C ∧ peak C f = f i := by
  induction C with
  | zero => omega
  | succ C ih =>
    rw [peak]
    by_cases h : peak C f ≤ f C
    · exact ⟨C, by omega, by omega⟩
    have hc : C ≠ 0 := by intro hz; subst C; simp [peak] at h
    obtain ⟨i, hi, he⟩ := ih (Nat.pos_of_ne_zero hc)
    exact ⟨i, by omega, by omega⟩

def col (c : Nat → Fin C) (j i : Nat) : Prop := (c i).val = j

def maxLoad (n : Nat) (c : Nat → Fin C) (a : Active) : Nat :=
  peak C (fun j => load n (col c j) a)

def capacity (n : Nat) (c : Nat → Fin C) (r : Nat) : Prop :=
  ∀ j, j < C → total n (fun x => tick (col c j x)) ≤ r

/-- E[2^Y] ≤ C 4^l when each column contains at most k l vertices. -/
theorem max_moment {n k l : Nat} (c : Nat → Fin C)
    (hk : 1 ≤ k) (hr : capacity n c (k*l)) :
    trials k n (fun a => 2^(maxLoad n c a)) ≤ C * (k^n * 4^l) := by
  have hcols : ∀ j, j < C → trials k n (fun a => 2^(load n (col c j) a)) ≤ k^n * 4^l := by
    intro j hj
    have h := load_moment hk n (col c j)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos
      (n := total n (fun x => tick (col c j x))) hk)
    rw [h, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (growth_bound (hr j hj))
  let f := fun a j => 2^(load n (col c j) a)
  have he : trials k n (fun a => 2^(maxLoad n c a)) ≤ trials k n (fun a => total C (f a)) := by
    apply trials_le
    intro a
    have hC := (c 0).isLt
    obtain ⟨j,hj,h⟩ := peak_attained (C := C) (by omega) (fun i => load n (col c i) a)
    unfold maxLoad
    rw [h]
    exact le_total (f a) hj
  rw [trials_total] at he
  apply Nat.le_trans he
  rw [← total_const]
  exact total_le hcols

theorem trials_add (k n : Nat) (f g : Active → Nat) :
    trials k n (fun a => f a + g a) = trials k n f + trials k n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [trials, trials, trials, ih (fun a => f (put a n true)) (fun a => g (put a n true)),
      ih (fun a => f (put a n false)) (fun a => g (put a n false)), Nat.mul_add]
    omega

/-- A dyadic substitute for Jensen's inequality applied to max load. -/
theorem expected_peak {n k l : Nat} (c : Nat → Fin C)
    (hk : 1 ≤ k) (hr : capacity n c (k*l)) (hc : C ≤ 2^l) :
    trials k n (maxLoad n c) ≤ k^n * (3*l+1) := by
  have h := max_moment c hk hr
  have hpow : trials k n (fun a => 2^(maxLoad n c a)) ≤ k^n * 2^(3*l) := by
    apply Nat.le_trans h
    rw [show 3*l = l + 2*l by omega, Nat.pow_add, Nat.pow_mul, Nat.mul_left_comm (k^n)]
    exact Nat.mul_le_mul_right _ hc
  -- For any y, y · 2^b ≤ b · 2^b + 2^y. Apply this at b = 3l.
  let b := 3*l
  have he : trials k n (fun a => maxLoad n c a * 2^b) ≤
      trials k n (fun a => b * 2^b + 2^(maxLoad n c a)) := by
    apply trials_le
    intro a
    let y := maxLoad n c a
    change y * 2^b ≤ b * 2^b + 2^y
    by_cases hy : y ≤ b
    · exact Nat.le_trans (Nat.mul_le_mul_right _ hy) (Nat.le_add_right _ _)
    have h1 := Nat.mul_le_mul_right (2^b) (Nat.le_of_lt (Nat.lt_two_pow_self (n := y-b)))
    rw [← Nat.pow_add, Nat.sub_add_cancel (show b ≤ y by omega), Nat.sub_mul] at h1
    omega
  rw [trials_scale, trials_add, trials_const hk] at he
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := 2) (n := b) (by omega))
  rw [Nat.mul_succ, Nat.add_mul, Nat.mul_assoc (k^n) (3*l)]
  unfold b at *
  omega

/-! ## An adaptive tour in order of round and column -/

/-- The round in which x is served, indexed from zero. -/
def round (c : Nat → Fin C) (a : Active) (x : Nat) :=
  load x (col c (c x).val) a

def slot (c : Nat → Fin C) (a : Active) (x : Nat) :=
  round c a x * C + (c x).val

theorem round_lt_load {x n : Nat} (c : Nat → Fin C) {a : Active}
    (hx : x < n) (ha : a x = true) :
    round c a x < load n (col c (c x).val) a := by
  have h := total_slice (fun i => tick (col c (c x).val i ∧ a i = true))
    (a := 0) (b := x+1) (n := n) (by omega)
  simp only [Nat.zero_add, total] at h
  rw [tick_yes (show col c (c x).val x ∧ a x = true from ⟨rfl,ha⟩)] at h
  exact h

theorem round_peak {x n : Nat} (c : Nat → Fin C) {a : Active}
    (hx : x < n) (ha : a x = true) : round c a x < maxLoad n c a :=
  Nat.lt_of_lt_of_le (round_lt_load c hx ha)
    (le_peak (fun j => load n (col c j) a) (c x).isLt)

theorem slot_ne {x y : Nat} (c : Nat → Fin C) {a : Active}
    (ha : a x = true) (hb : a y = true) (hne : x ≠ y) : slot c a x ≠ slot c a y := by
  intro he
  unfold slot at he
  have hr : round c a x = round c a y := by
    by_cases h : round c a x < round c a y
    · have hu := Nat.mul_le_mul_right C (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at hu
      omega
    by_cases g : round c a y < round c a x
    · have hu := Nat.mul_le_mul_right C (Nat.succ_le_of_lt g)
      rw [Nat.succ_mul] at hu
      omega
    omega
  rw [hr] at he
  have hc : (c x).val = (c y).val := by omega
  by_cases h : x < y
  · have ht := round_lt_load c h ha
    rw [hc] at ht
    exact (Nat.ne_of_lt ht) hr
  have ht := round_lt_load (x := y) (n := x) c (by omega) hb
  rw [← hc] at ht
  exact (Nat.ne_of_lt ht) hr.symm

theorem forward_cost (c : Nat → Fin C) (a : Active) {x y : Nat}
    (h : slot c a x < slot c a y) :
    slot c a x + dist c x y ≤ slot c a y := by
  unfold slot at *
  have hr : round c a x ≤ round c a y := by
    apply Classical.byContradiction
    intro e
    have h' := Nat.mul_le_mul_right C (show round c a y+1 ≤ round c a x by omega)
    rw [Nat.succ_mul] at h'
    omega
  have he := Nat.mul_le_mul_right C hr
  unfold dist
  split
  · omega
  split
  · omega
  have h' := Nat.mul_le_mul_right C (show round c a x+1 ≤ round c a y by
    by_cases e : round c a x = round c a y
    · rw [e] at h; omega
    omega)
  rw [Nat.succ_mul] at h'
  omega

theorem closing_cost (c : Nat → Fin C) (a : Active) {n x : Nat} (y : Nat)
    (h : round c a x < maxLoad n c a) :
    slot c a x + dist c x y ≤ maxLoad n c a * C + slot c a y := by
  have hu := Nat.mul_le_mul_right C (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hu
  unfold slot dist
  split
  · omega
  split <;> omega

/-- Traverse the rest of the list and return to first. -/
def remaining (c : Nat → Fin C) (first : Nat) : Nat → List Nat → Nat
  | x, [] => dist c x first
  | x, y::ys => dist c x y + remaining c first y ys

def cycle (c : Nat → Fin C) : List Nat → Nat
  | [] => 0
  | x::xs => remaining c x x xs

theorem route_bound (n : Nat) (c : Nat → Fin C) (a : Active)
    (start x : Nat) (xs : List Nat)
    (hs : (x::xs).Pairwise (fun i j => slot c a i < slot c a j))
    (hr : ∀ i ∈ x::xs, round c a i < maxLoad n c a) :
    slot c a x + remaining c start x xs ≤ maxLoad n c a * C + slot c a start := by
  induction xs generalizing x with
  | nil => exact closing_cost c a start (hr _ (by simp))
  | cons y ys ih =>
    have hd := List.pairwise_cons.mp hs
    have hf := forward_cost c a (hd.1 y (by simp))
    have ht := ih y hd.2 (fun i hi => hr i (List.mem_cons_of_mem _ hi))
    rw [remaining]
    omega

def activeList (n : Nat) (a : Active) := (List.range n).filter a

/-- The adaptive route visits the first active customer of each column
in order, then the second of each column, and so on. -/
def adaptive (n : Nat) (c : Nat → Fin C) (a : Active) :=
  (activeList n a).mergeSort (fun x y => decide (slot c a x ≤ slot c a y))

theorem adaptive_perm (n : Nat) (c : Nat → Fin C) (a : Active) :
    (adaptive n c a).Perm (activeList n a) := List.mergeSort_perm _ _

theorem adaptive_bound (n : Nat) (c : Nat → Fin C) (a : Active) :
    cycle c (adaptive n c a) ≤ maxLoad n c a * C := by
  have hperm := adaptive_perm n c a
  have hm : ∀ x ∈ adaptive n c a, x < n ∧ a x = true := by
    intro x hx
    simpa only [activeList, List.mem_filter, List.mem_range] using hperm.mem_iff.mp hx
  have hnodup : (adaptive n c a).Pairwise (fun x y => x ≠ y) :=
    hperm.symm.nodup (List.Nodup.sublist List.filter_sublist List.nodup_range)
  have hsort : (adaptive n c a).Pairwise (fun x y => slot c a x ≤ slot c a y) := by
    have h := List.sorted_mergeSort (le := fun x y => decide (slot c a x ≤ slot c a y))
      (by intro x y z; simp; omega) (by intro x y; simp; omega) (activeList n a)
    simpa only [adaptive, decide_eq_true_eq] using h
  have hlt : (adaptive n c a).Pairwise (fun x y => slot c a x < slot c a y) := by
    apply (hsort.and hnodup).imp_of_mem
    intro x y hx hy hxy
    exact Nat.lt_of_le_of_ne hxy.1 (slot_ne c (hm x hx).2 (hm y hy).2 hxy.2)
  have hr : ∀ x ∈ adaptive n c a, round c a x < maxLoad n c a :=
    fun x hx => round_peak c (hm x hx).1 (hm x hx).2
  cases he : adaptive n c a with
  | nil => simp [cycle]
  | cons x xs =>
    rw [he] at hlt hr
    have hh := route_bound n c a x x xs hlt hr
    rw [cycle]
    omega

/-- Weighted cost of a feasible adaptive route, an upper bound on the
weighted optimum. -/
def post (n k : Nat) (c : Nat → Fin C) :=
  trials k n (fun a => cycle c (adaptive n c a))

theorem post_bound {n k l : Nat} (c : Nat → Fin C)
    (hk : 1 ≤ k) (hr : capacity n c (k*l)) (hc : C ≤ 2^l) :
    post n k c ≤ k^n * (3*l+1) * C := by
  have h := trials_le (n := n) (k := k) (f := fun a => cycle c (adaptive n c a))
    (g := fun a => maxLoad n c a * C) (adaptive_bound n c)
  rw [trials_scale] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (expected_peak c hk hr hc))

/-! ## A balanced grid for each sufficiently large n -/

/-- Balanced canonical assignment. -/
def balanced {C : Nat} (hc : 0 < C) (i : Nat) : Fin C := ⟨i%C, Nat.mod_lt i hc⟩

theorem balanced_capacity {n r : Nat} (hc : 0 < C) (hn : n ≤ r*C) :
    capacity n (balanced hc) r := by
  intro j _
  let p := col (balanced hc) j
  have hshort := short_count n r p (fun x => x / C) (by
    intro x y hx hy px py he
    change x/C = y/C at he
    change x%C = j at px
    change y%C = j at py
    have hx' := Nat.div_add_mod x C
    rw [he, px, ← py, Nat.div_add_mod] at hx'
    exact hx'.symm)
  apply Nat.le_trans _ hshort
  apply total_le
  intro i hi
  have hv : i/C < r := (Nat.div_lt_iff_lt_mul hc).2 (by omega)
  simp [p, hv]

theorem least_exists {P : Nat → Prop} (h : ∃ m, P m) :
    ∃ m, P m ∧ ∀ s, P s → m ≤ s := by
  obtain ⟨m,hm⟩ := h
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hs : ∃ s, s < m ∧ P s
    · obtain ⟨s,hsm,hp⟩ := hs
      exact ih s hsm hp
    exact ⟨m,hm,fun s hp => Nat.le_of_not_lt (fun hlt => hs ⟨s,hlt,hp⟩)⟩

/-- The dyadic length is within an additive constant of log₂ n. -/
def bits (n : Nat) := n.log2 + 1

theorem bits_le {n : Nat} (hn : 16384 ≤ n) : 512 * bits n ≤ n := by
  have h : 14 ≤ n.log2 := by
    apply Nat.le_of_not_lt
    intro hlt
    have hp := Nat.pow_le_pow_right (n := 2) (i := n.log2+1) (j := 14) (by omega) hlt
    have hu := Nat.lt_log2_self (n := n)
    change 2^(n.log2+1) ≤ 16384 at hp
    omega
  have aux : ∀ m, 14 ≤ m → 512 * (m+1) ≤ 2^m := by
    intro m hm
    induction hm with
    | refl => decide
    | step m ih => rw [Nat.pow_succ]; omega
  exact Nat.le_trans (aux _ h) (Nat.log2_self_le (by omega))

/-- Choose k minimally so n ≤ k³ · bits n. This equivalent parameter
choice avoids real logarithms and ceilings, and works for every large n. -/
theorem choose_scale {n : Nat} (hn : 16384 ≤ n) :
    ∃ k, 8 ≤ k ∧ k^2 ≤ n ∧ n ≤ k^3 * bits n ∧ k^3 * bits n ≤ 8*n := by
  have hl : 1 ≤ bits n := by unfold bits; omega
  obtain ⟨k,hk,hmin⟩ := least_exists (P := fun k => n ≤ k^3 * bits n) (by
    refine ⟨n, ?_⟩
    change n ≤ n^3 * bits n
    rw [Nat.pow_succ n 2, Nat.mul_comm (n^2), Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by omega)) hl))
  have hk8 : 8 ≤ k := by
    by_cases h : k ≤ 7
    · have hsmall := Nat.mul_le_mul_right (bits n) (Nat.pow_le_pow_left h 3)
      change k^3 * bits n ≤ 343 * bits n at hsmall
      have := bits_le hn
      omega
    omega
  have hpre : (k-1)^3 * bits n < n :=
    Nat.lt_of_not_ge (fun he => Nat.not_le_of_lt (show k-1 < k by omega) (hmin _ he))
  have hm : k ≤ 2*(k-1) := by omega
  have hc : k^2 ≤ (k-1)^3 := by
    have hh := Nat.pow_le_pow_left hm 2
    rw [Nat.mul_pow] at hh
    rw [Nat.pow_succ (k-1) 2, Nat.mul_comm]
    exact Nat.le_trans hh (Nat.mul_le_mul_right _ (show 2^2 ≤ k-1 by omega))
  have hc' := Nat.le_trans hc (Nat.le_mul_of_pos_right ((k-1)^3) hl)
  have hh := Nat.mul_le_mul_right (bits n) (Nat.pow_le_pow_left hm 3)
  rw [Nat.mul_pow, Nat.mul_assoc] at hh
  exact ⟨k,hk8,by omega,hk,Nat.le_trans hh (Nat.mul_le_mul_left 8 (Nat.le_of_lt hpre))⟩

/-- A priori costs for arbitrary column sequences versus an explicit
adaptive route in the balanced instance, without division or asymptotics.
Both weights have the same denominator k^n. -/
theorem gap_witness {n : Nat} (hn : 16384 ≤ n) :
    ∃ (k : Nat) (c : Nat → Fin (k^2)),
      8 ≤ k ∧ n ≤ k^3 * bits n ∧ k^3 * bits n ≤ 8*n ∧
      capacity n c (k * bits n) ∧
      ∀ d : Nat → Fin (k^2), k * post n k c ≤ 16384 * trials k n (cost n d) := by
  obtain ⟨k,hk,hc,hlo,hhi⟩ := choose_scale hn
  have hk1 : 1 ≤ k := by omega
  have hk2 : 0 < k^2 := Nat.pow_pos hk1
  let c := balanced hk2
  have hcap : capacity n c (k * bits n) := by
    apply balanced_capacity
    rw [Nat.pow_succ k 2] at hlo
    rw [Nat.mul_comm, ← Nat.mul_assoc]
    exact hlo
  refine ⟨k, c, hk, hlo, hhi, hcap, ?_⟩
  intro d
  have hl : 1 ≤ bits n := by unfold bits; omega
  have hcol : k^2 ≤ 2^bits n := Nat.le_trans hc (Nat.le_of_lt Nat.lt_log2_self)
  have hpost := post_bound c hk1 hcap hcol
  have hkn : k ≤ n := Nat.le_trans (by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ hk1) hc
  have hfix := fixed_lower d hk hkn
  calc
    k * post n k c ≤ k * (k^n * (3 * bits n + 1) * k^2) := Nat.mul_le_mul_left _ hpost
    _ = k^n * (k^3 * (3*bits n + 1)) := by rw [Nat.pow_succ k 2]; ac_rfl
    _ ≤ k^n * (k^3 * (4*bits n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 4 * (k^n * (k^3 * bits n)) := by ac_rfl
    _ ≤ 4 * (k^n * (8*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hhi)
    _ = 32 * (k^n * n) := by change _ = (4*8) * (k^n * n); ac_rfl
    _ ≤ 16384 * trials k n (cost n d) := by omega

/-! ## Equivalence of the arc sum and the cyclic list cost -/

theorem row_ident {n x y : Nat} {a : Active} (c : Nat → Fin C) (hy : y < n)
    (h : ∀ z, z < n → x ≠ z → (edge n a x z ↔ z = y)) :
    total n (arc n c a x) = dist c x y := by
  have hu : total n (fun z => tick (z = y)) = 1 := by
    have hh := le_total (fun z => tick (z = y)) hy
    change tick (y = y) ≤ _ at hh
    rw [tick_yes rfl] at hh
    exact Nat.le_antisymm (unique_tick _ _ (fun _ _ _ _ ha hb => ha.trans hb.symm)) hh
  have hh : total n (arc n c a x) = total n (fun z => tick (z = y) * dist c x y) := by
    have he : ∀ z, z < n → arc n c a x z = tick (z = y) * dist c x y := by
      intro z hz
      unfold arc
      by_cases e : z = y
      · subst z
        by_cases hxy : x = y
        · simp [hxy]
        rw [tick_yes ((h y hy hxy).2 rfl), tick_yes rfl]
      · by_cases ex : x = z
        · simp [ex, tick, e]
        have hn := mt (h z hz ex).1 e
        rw [tick_no hn, tick_no e, Nat.zero_mul, Nat.zero_mul]
    apply Nat.le_antisymm <;> apply total_le <;> intro z hz <;> rw [he z hz] <;> omega
  rw [hh, total_mul, hu, Nat.one_mul]

theorem sum_snoc (l : List Nat) (x : Nat) : (l ++ [x]).sum = l.sum + x := by
  induction l with
  | nil => simp
  | cons i is ih => simp [ih, Nat.add_assoc]

theorem active_sum (a : Active) (f : Nat → Nat) (h : ∀ i, a i ≠ true → f i = 0) (n : Nat) :
    total n f = ((activeList n a).map f).sum := by
  unfold activeList
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, List.range_succ, List.filter_append, List.map_append]
    by_cases ha : a n = true
    · simp [ha, sum_snoc]
    · simp [ha, h n ha]

theorem remaining_eq {n : Nat} {a : Active} (c : Nat → Fin C) (s x : Nat) (xs : List Nat)
    (hs : s < n ∧ a s = true)
    (hmin : ∀ z, z < n → a z = true → s ≤ z)
    (hm : ∀ z ∈ x::xs, z < n ∧ a z = true)
    (hcov : ∀ z, z < n → a z = true → x < z → z ∈ xs)
    (hsort : (x::xs).Pairwise (fun i j => i < j)) :
    ((x::xs).map (fun i => total n (arc n c a i))).sum = remaining c s x xs := by
  induction xs generalizing x with
  | nil =>
    have hx := hm x (by simp)
    have hr : total n (arc n c a x) = dist c x s := by
      apply row_ident c hs.1
      intro z hz hne
      have hmax : ∀ w, w < n → a w = true → w ≤ x := by
        intro w hw haw
        exact Nat.le_of_not_lt (fun e => by have := hcov w hw haw e; simp at this)
      constructor
      · intro he
        have hl := hmax z hz he.2.2.1
        have hg := hmin z hz he.2.2.1
        by_cases e : z = s
        · exact e
        exact False.elim (he.2.2.2 s hs.1 (by rw [if_neg (by omega)]; omega) hs.2)
      · intro h
        subst z
        refine ⟨hne,hx.2,hs.2,?_⟩
        intro w hw hbw haw
        have h₁ := hmin w hw haw
        have h₂ := hmax w hw haw
        have h₃ := hmin x hx.1 hx.2
        rw [if_neg (by omega)] at hbw
        omega
    simp [remaining, hr]
  | cons y ys ih =>
    have hx := hm x (by simp)
    have hy := hm y (by simp)
    have hs' := List.pairwise_cons.mp hsort
    have hxy := hs'.1 y (by simp)
    have hlt := (List.pairwise_cons.mp hs'.2).1
    have hfirst : ∀ z, z < n → a z = true → x < z → y ≤ z := by
      intro z hz ha hz'
      rcases List.mem_cons.mp (hcov z hz ha hz') with e | hm'
      · omega
      · exact Nat.le_of_lt (hlt _ hm')
    have hr : total n (arc n c a x) = dist c x y := by
      apply row_ident c hy.1
      intro z hz hne
      constructor
      · intro he
        by_cases e : z = y
        · exact e
        apply False.elim
        apply he.2.2.2 y hy.1 _ hy.2
        split
        · have := hfirst z hz he.2.2.1 (by omega)
          omega
        omega
      · intro h
        subst z
        refine ⟨hne,hx.2,hy.2,?_⟩
        intro w hw hbw haw
        rw [if_pos hxy] at hbw
        have := hfirst w hw haw hbw.1
        omega
    have hc : ∀ z, z<n → a z = true → y<z → z ∈ ys := by
      intro z hz ha hz'
      rcases List.mem_cons.mp (hcov z hz ha (by omega)) with e | hm'
      · omega
      · exact hm'
    rw [List.map_cons, List.sum_cons, hr, remaining,
      ih y (fun z hz => hm z (List.mem_cons_of_mem _ hz)) hc hs'.2]

/-- The pair-indicator cost used to charge blocks equals the cost of
filtering the fixed order and summing successive lengths cyclically. -/
theorem cost_eq_cycle (n : Nat) (c : Nat → Fin C) (a : Active) :
    cost n c a = cycle c (activeList n a) := by
  have hz : ∀ i, a i ≠ true → total n (arc n c a i) = 0 := by
    intro i hi
    have h : arc n c a i = fun _ => 0 := by
      funext j
      simp [arc, edge, tick, hi]
    rw [h, total_const, Nat.mul_zero]
  unfold cost
  rw [active_sum a _ hz]
  have hm : ∀ z, z ∈ activeList n a ↔ z<n ∧ a z = true := by simp [activeList]
  have hs : (activeList n a).Pairwise (fun i j => i < j) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  cases he : activeList n a with
  | nil => simp [cycle]
  | cons x xs =>
    rw [he] at hm hs
    apply remaining_eq c x x xs ((hm x).1 (by simp)) _ (fun z => (hm z).1) _ hs
    · intro z hz ha
      rcases List.mem_cons.mp ((hm z).2 ⟨hz,ha⟩) with e | hm'
      · omega
      exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 z hm')
    · intro z hz ha hlt
      rcases List.mem_cons.mp ((hm z).2 ⟨hz,ha⟩) with e | hm'
      · omega
      exact hm'

/-! ## Exchangeability and relabeling of a fixed tour -/

/-- Take a weighted sum over all choices at the indicated positions,
leaving the other bits of a unchanged. -/
def spread (k : Nat) (f : Active → Nat) : List Nat → Active → Nat
  | [], a => f a
  | i::is, a => spread k f is (put a i true) +
    (k-1) * spread k f is (put a i false)

theorem spread_snoc (k : Nat) (f : Active → Nat) (l : List Nat) (i : Nat) (a : Active) :
    spread k f (l ++ [i]) a =
    spread k (fun b => f (put b i true) + (k-1) * f (put b i false)) l a := by
  induction l generalizing a with
  | nil => rfl
  | cons j js ih => simp only [List.cons_append, spread, ih]

theorem spread_range (n k : Nat) (f : Active → Nat) :
    spread k f (List.range n) (fun _ => false) = trials k n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, spread_snoc, ih, trials_add, trials]
    have hc : (fun a => (k-1) * f (put a n false)) =
        (fun a => f (put a n false) * (k-1)) := by
      funext; exact Nat.mul_comm _ _
    rw [hc, trials_scale, Nat.mul_comm _ (k-1)]

theorem put_swap {i j : Nat} (h : i ≠ j) (a : Active) (v w : Bool) :
    put (put a i v) j w = put (put a j w) i v := by
  funext x
  unfold put
  split <;> split <;> simp_all

theorem spread_perm {l r : List Nat} (h : l.Perm r) (k : Nat) (f : Active → Nat) (a : Active) :
    spread k f l a = spread k f r a := by
  induction h generalizing a with
  | nil => rfl
  | cons i h ih => simp only [spread, ih]
  | trans h g ih ig => exact (ih _).trans (ig _)
  | swap i j is =>
    by_cases e : j = i
    · subst j; rfl
    simp only [spread, put_swap e, Nat.mul_add]
    omega

theorem put_map (π : Nat → Nat) (hi : ∀ x y, π x = π y → x = y)
    (a : Active) (i : Nat) (v : Bool) :
    (put a (π i) v) ∘ π = put (a ∘ π) i v := by
  funext x
  by_cases h : x = i
  · simp [put, h]
  simp [put, h, mt (hi x i) h]

theorem spread_map (π : Nat → Nat) (hi : ∀ x y, π x = π y → x = y)
    (k : Nat) (l : List Nat) (f : Active → Nat) (a : Active) :
    spread k (fun b => f (b ∘ π)) (l.map π) a = spread k f l (a ∘ π) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, spread, ih, put_map π hi]

/-- The product law with common parameter is invariant under relabeling. -/
theorem exchangeable (π : Nat → Nat) (hi : ∀ x y, π x = π y → x = y)
    (k n : Nat) (hp : ((List.range n).map π).Perm (List.range n)) (f : Active → Nat) :
    trials k n (fun a => f (a ∘ π)) = trials k n f := by
  rw [← spread_range, ← spread_range, ← spread_perm hp k, spread_map π hi]
  rfl

theorem cycle_map (c : Nat → Fin C) (π : Nat → Nat) (hi : ∀ x y, π x = π y → x = y)
    (l : List Nat) : cycle c (l.map π) = cycle (c ∘ π) l := by
  have hd : ∀ i j, dist c (π i) (π j) = dist (c ∘ π) i j := by
    intro i j
    by_cases h : i = j
    · simp [h]
    simp [dist, h, mt (hi i j) h]
  have hr : ∀ (xs : List Nat) (s x : Nat),
      remaining c (π s) (π x) (xs.map π) = remaining (c ∘ π) s x xs := by
    intro xs
    induction xs with
    | nil => intro s x; exact hd x s
    | cons y ys ih => intro s x; simp only [List.map_cons, remaining, hd, ih]
  cases l with
  | nil => rfl
  | cons x xs => exact hr xs x x

/-- Every fixed order of the n customer labels defines a permutation
of natural positions by leaving all positions from n onward fixed. -/
theorem order_map {n : Nat} {l : List Nat} (h : l.Perm (List.range n)) :
    ∃ π : Nat → Nat, (List.range n).map π = l ∧ ∀ x y, π x = π y → x = y := by
  have hl : l.length = n := by simpa using h.length_eq
  let π := fun i => if hi : i < l.length then l[i] else i
  have hb : ∀ i, i < l.length → π i < n := by
    intro i hi
    simp only [π, dif_pos hi]
    exact List.mem_range.mp (h.mem_iff.mp (List.getElem_mem hi))
  refine ⟨π,?_,?_⟩
  · apply List.ext_getElem (by simp [hl])
    intro i hi hi'
    rw [List.getElem_map, List.getElem_range]
    exact dif_pos hi'
  · intro i j he
    by_cases hi : i < l.length
    · by_cases hj : j < l.length
      · apply List.getElem?_inj hi (h.symm.nodup List.nodup_range)
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
        simp only [π, dif_pos hi, dif_pos hj] at he
        rw [he]
      have := hb i hi
      have hπ : π j = j := dif_neg hj
      omega
    have hπ : π i = i := dif_neg hi
    by_cases hj : j < l.length
    · have := hb j hj
      omega
    have hπ' : π j = j := dif_neg hj
    omega

/-- Passing from a fixed order of customer labels to the column
sequence indexed by tour positions preserves the exact expected cost. -/
theorem reindex (c : Nat → Fin C) {n k : Nat} {l : List Nat} (h : l.Perm (List.range n)) :
    ∃ d : Nat → Fin C, trials k n (fun a => cycle c (l.filter a)) = trials k n (cost n d) := by
  obtain ⟨π,he,hi⟩ := order_map h
  have hp : ((List.range n).map π).Perm (List.range n) := he.symm ▸ h
  refine ⟨c ∘ π, ?_⟩
  rw [← exchangeable π hi k n hp (cost n (c ∘ π)), ← he]
  apply congrArg (trials k n)
  funext a
  rw [List.filter_map, cycle_map c π hi, cost_eq_cycle]
  rfl

end
end Gap.Grid
