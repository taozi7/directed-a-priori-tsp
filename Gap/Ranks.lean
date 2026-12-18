import Std

/-!
# Integral ranks (Section 7.1)

We model each of the three finite sets (customers, zero-reward arcs and
nonempty labels) by a type with a duplicate-free exhaustive enumeration.
Nodes need no enumeration. Each customer indexes its capacity-one arc,
so parallel arcs remain distinguishable. Conservation is expressed in
weak form, tested against **all** integer-valued node functions. Taking
the indicator of one node gives its usual balance equation.

The proof constructs optimal integral flows and residual potentials.
For the fit statement we use the consequences of the geometry of a visit:
all hits lie between their own labelled endpoints and two distinct hits on
one label are comparable. No use is made of an optimal flow preserving pairs.
-/

namespace Gap.Ranks
open scoped Classical
noncomputable section

variable {α β : Type}

/-- A finite domain. No instances outside this file are required. -/
structure Domain (α : Type) where
  items : List α
  unique : items.Nodup
  full : ∀ x, x ∈ items

def total (l : List α) (f : α → Int) : Int := (l.map f).sum

@[simp] theorem total_nil (f : α → Int) : total [] f = 0 := rfl

@[simp] theorem total_cons (x : α) (l : List α) (f : α → Int) :
    total (x :: l) f = f x + total l f := by simp [total]

@[simp] theorem total_zero (l : List α) : total l (fun _ => 0) = 0 := by
  induction l <;> simp [*]

@[simp] theorem total_one (l : List α) : total l (fun _ => 1) = l.length := by
  induction l <;> simp [*, Int.add_comm]

theorem total_le {l : List α} {f g : α → Int}
    (h : ∀ x, x ∈ l → f x ≤ g x) : total l f ≤ total l g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    simp only [total_cons]
    omega

theorem total_eq {l : List α} {f g : α → Int}
    (h : ∀ x, x ∈ l → f x = g x) : total l f = total l g := by
  exact Int.le_antisymm (total_le (fun x hx => by rw [h x hx]; exact Int.le_refl _))
    (total_le (fun x hx => by rw [h x hx]; exact Int.le_refl _))

theorem total_add (l : List α) (f g : α → Int) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [total_cons, ih]
    omega

theorem total_mul (l : List α) (f : α → Int) (a : Int) :
    total l f * a = total l (fun x => f x * a) := by
  induction l <;> simp [Int.add_mul, *]

theorem total_swap (l : List α) (k : List β) (f : α → β → Int) :
    total l (fun x => total k (f x)) = total k (fun y => total l (fun x => f x y)) := by
  induction l <;> simp [total_add, *]

def ind (P : Prop) : Int := if P then 1 else 0
def count (l : List α) (P : α → Prop) : Int := total l (fun x => ind (P x))

theorem count_bounds (l : List α) (P : α → Prop) :
    0 ≤ count l P ∧ count l P ≤ l.length := by
  unfold count
  constructor
  · rw [← total_zero l]
    exact total_le fun x _ => by unfold ind; split <;> omega
  · rw [← total_one l]
    exact total_le fun x _ => by unfold ind; split <;> omega

theorem count_unique {l : List α} (hl : l.Nodup) (P : α → Prop)
    (h : ∀ x y, P x → P y → x = y) : count l P ≤ 1 := by
  induction l with
  | nil => simp [count]
  | cons x xs ih =>
    obtain ⟨hx, hr⟩ := List.nodup_cons.mp hl
    change total _ _ ≤ _
    rw [total_cons]
    by_cases hp : P x
    · have hz : total xs (fun y => ind (P y)) = 0 := by
        rw [← total_zero xs]
        apply total_eq
        intro y hy
        have hn : ¬P y := fun hpy => hx ((h y x hpy hp) ▸ hy)
        simp [ind, hn]
      rw [hz]; simp [ind, hp]
    · simpa [ind, hp, count] using ih hr

theorem total_delta (d : Domain α) (a : α) (f : α → Int) :
    total d.items (fun e => if e = a then f e else 0) = f a := by
  have hd := d.unique
  have ha := d.full a
  generalize d.items = l at *
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx, hr⟩ := List.nodup_cons.mp hd
    rw [total_cons]
    by_cases h : x = a
    · subst x
      have hz : total xs (fun e => if e = a then f e else 0) = 0 := by
        rw [← total_zero xs]
        apply total_eq
        intro e he
        have hn : e ≠ a := fun heq => hx (heq ▸ he)
        simp [hn]
      simp [hz]
    · rw [if_neg h, Int.zero_add]
      exact ih hr (by simpa [h, Ne.symm h] using ha)

/-- A bounded, inhabited predicate on integers has a greatest witness. -/
theorem greatest {P : Int → Prop} (u : Int) (hu : ∀ n, P n → n ≤ u)
    (hne : ∃ n, P n) : ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  obtain ⟨v, hv⟩ := hne
  have aux : ∀ k : Nat, ∀ x : Int, P x → u - x ≤ (k : Int) →
      ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
    intro k
    induction k with
    | zero =>
      intro x hx hg
      exact ⟨x, hx, fun n hn => by have := hu n hn; omega⟩
    | succ k ih =>
      intro x hx hg
      by_cases ht : ∃ y, P y ∧ x < y
      · obtain ⟨y, hy, hxy⟩ := ht
        exact ih y hy (by omega)
      · exact ⟨x, hx, fun n hn => by
          have h : ¬x < n := fun hh => ht ⟨n, hn, hh⟩
          omega⟩
  exact aux (u - v).toNat v hv (by omega)

variable {I C A N : Type}

structure Network (I C A N : Type) where
  labels : Domain I
  customers : Domain C
  free : Domain A
  src : I → N
  dst : I → N
  tail : C ⊕ A → N
  head : C ⊕ A → N
  direct : I → A
  direct_tail : ∀ i, tail (.inr (direct i)) = src i
  direct_head : ∀ i, head (.inr (direct i)) = dst i
  parallel : C → A
  parallel_tail : ∀ v, tail (.inr (parallel v)) = tail (.inl v)
  parallel_head : ∀ v, head (.inr (parallel v)) = head (.inl v)

namespace Network
variable (D : Network I C A N)

def weight : C ⊕ A → Int
  | .inl _ => 1
  | .inr _ => 0

def ok (e : C ⊕ A) (m : Int) : Prop := 0 ≤ m ∧ (weight e = 1 → m ≤ 1)
abbrev Flow (C A : Type) := C ⊕ A → Int

def dot (f g : Flow C A) : Int :=
  total D.customers.items (fun v => f (.inl v) * g (.inl v)) +
  total D.free.items (fun a => f (.inr a) * g (.inr a))

def diff (p : N → Int) (e : C ⊕ A) : Int := p (D.head e) - p (D.tail e)
def terminals (p : N → Int) : Int :=
  total D.labels.items (fun i => p (D.dst i) - p (D.src i))

def Feasible (f : Flow C A) : Prop :=
  (∀ e, ok e (f e)) ∧ ∀ p, D.dot f (D.diff p) = D.terminals p

def Optimal (f : Flow C A) : Prop :=
  D.Feasible f ∧ ∀ g, D.Feasible g → D.dot g weight ≤ D.dot f weight

theorem score (f : Flow C A) :
    D.dot f weight = total D.customers.items (fun v => f (.inl v)) := by
  simp [dot, weight]

theorem score_le {f : Flow C A} (h : ∀ e, ok e (f e)) :
    D.dot f weight ≤ D.customers.items.length := by
  rw [D.score, ← total_one D.customers.items]
  exact total_le fun v _ => (h (.inl v)).2 rfl

def bump (f : Flow C A) (e : C ⊕ A) (k : Int) : Flow C A :=
  fun j => f j + if j = e then k else 0

theorem ite_mul (p : Prop) [Decidable p] (a b c : Int) :
    (if p then a else b) * c = (if p then a * c else b * c) := by split <;> rfl

theorem dot_bump (f g : Flow C A) (e : C ⊕ A) (k : Int) :
    D.dot (bump f e k) g = D.dot f g + k * g e := by
  cases e with
  | inl v =>
    have h := total_delta D.customers v (fun j => k * g (.inl j))
    simp only [dot, bump, Int.add_mul, ite_mul, Int.zero_mul, total_add,
      Sum.inl.injEq, reduceCtorEq, if_false, total_zero, h]
    omega
  | inr a =>
    have h := total_delta D.free a (fun j => k * g (.inr j))
    simp only [dot, bump, Int.add_mul, ite_mul, Int.zero_mul, total_add,
      Sum.inr.injEq, reduceCtorEq, if_false, total_zero, h]
    omega

theorem feasible_exists : ∃ f, D.Feasible f := by
  suffices aux : ∀ l : List I, ∃ f : Flow C A, (∀ e, ok e (f e)) ∧
      ∀ p, D.dot f (D.diff p) = total l (fun i => p (D.dst i) - p (D.src i)) from
    aux D.labels.items
  intro l
  induction l with
  | nil =>
    refine ⟨fun _ => 0, fun _ => by simp [ok], fun _ => by simp [dot]⟩
  | cons i is ih =>
    obtain ⟨f, hf, he⟩ := ih
    refine ⟨bump f (.inr (D.direct i)) 1, ?_, ?_⟩
    · intro j
      by_cases hj : j = .inr (D.direct i)
      · subst j
        have hx := (hf (.inr (D.direct i))).1
        simp [bump, ok, weight]
        omega
      · simpa [bump, hj] using hf j
    · intro p
      rw [D.dot_bump, he, total_cons]
      simp [diff, D.direct_head, D.direct_tail, Int.add_comm]

theorem optimal_exists : ∃ f, D.Optimal f := by
  let P (z : Int) := ∃ f, D.Feasible f ∧ D.dot f weight = z
  obtain ⟨f, hf⟩ := D.feasible_exists
  have hu : ∀ z, P z → z ≤ (D.customers.items.length : Int) := by
    rintro _ ⟨g, hg, rfl⟩
    exact D.score_le hg.1
  obtain ⟨m, ⟨g, hg, he⟩, hmax⟩ :=
    greatest _ hu ⟨_, f, hf, rfl⟩
  exact ⟨g, hg, fun j hj => by rw [he]; exact hmax _ ⟨j, hj, rfl⟩⟩

/-- A residual arc of positive integral capacity. -/
inductive Step (D : Network I C A N) (f : Flow C A) : N → N → Int → Prop
  | fwd (e : C ⊕ A) (h : ok e (f e + 1)) : Step D f (D.tail e) (D.head e) (weight e)
  | rev (e : C ⊕ A) (h : 0 < f e) : Step D f (D.head e) (D.tail e) (-weight e)

/-- A path with distinct tails. Its last node may equal a tail, allowing a cycle.
The predicate in the last argument records exactly the tails. -/
inductive Path (D : Network I C A N) (f : Flow C A) : N → N → Int → (N → Prop) → Prop
  | nil (x : N) : Path D f x x 0 (fun _ => False)
  | cons {x y z : N} {w u : Int} {S : N → Prop}
      (step : D.Step f x y w) (rest : Path D f y z u S) (fresh : ¬ S x) :
      Path D f x z (w + u) (fun t => t = x ∨ S t)

variable {D : Network I C A N} {f : Flow C A} {x y z : N} {S : N → Prop} {w : Int}

/-- Split before the unique occurrence of a given tail. -/
theorem Path.split (h : D.Path f x y w S) (hz : S z) :
    ∃ u v T U, D.Path f x z u T ∧ D.Path f z y v U ∧ w = u + v ∧
      ¬ T z ∧ ∀ t, T t → S t := by
  induction h with
  | nil => contradiction
  | @cons x b y k m R step rest fresh ih =>
    rcases hz with rfl | hz
    · exact ⟨0, _, _, _, .nil _, .cons step rest fresh, by omega,
        fun h => h, fun _ h => False.elim h⟩
    · obtain ⟨u, v, T, U, h1, h2, hw, hn, ht⟩ := ih hz
      refine ⟨k + u, v, _, U, .cons step h1 (fun h => fresh (ht _ h)), h2,
        by omega, ?_, ?_⟩
      · rintro (rfl | h)
        · exact fresh hz
        · exact hn h
      · rintro t (h | h)
        · exact .inl h
        · exact .inr (ht _ h)

/-- Augment by one. If an arc's tail is absent it has not been increased,
and if its head is absent it has not been decreased. These two invariants
ensure that the next step remains admissible. -/
theorem Path.augment (h : D.Path f x y w S) (hf : ∀ e, ok e (f e)) :
    ∃ g, (∀ e, ok e (g e)) ∧ D.dot g weight = D.dot f weight + w ∧
      (∀ p, D.dot g (D.diff p) = D.dot f (D.diff p) + (p y - p x)) ∧
      (∀ e, ¬S (D.tail e) → g e ≤ f e) ∧
      (∀ e, ¬S (D.head e) → f e ≤ g e) := by
  induction h with
  | nil =>
    exact ⟨f, hf, by simp, fun p => by simp, fun _ _ => Int.le_refl _,
      fun _ _ => Int.le_refl _⟩
  | @cons x b y k m R step rest fresh ih =>
    obtain ⟨g, hg, hscore, hdiv, htail, hhead⟩ := ih
    cases step with
    | fwd e he =>
      refine ⟨bump g e 1, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = e
        · subst j
          have he1 := htail e fresh
          have he2 := (hg e).1
          simp only [bump, if_true, ok]
          exact ⟨by omega, fun hw => by have := he.2 hw; omega⟩
        · simpa [bump, hj] using hg j
      · rw [dot_bump, hscore, Int.one_mul]
        omega
      · intro p
        rw [dot_bump, hdiv, Int.one_mul]
        unfold diff
        omega
      · intro j hj
        have hne : j ≠ e := by rintro rfl; exact hj (.inl rfl)
        simpa [bump, hne] using htail j (fun h => hj (.inr h))
      · intro j hj
        have := hhead j (fun h => hj (.inr h))
        unfold bump
        split <;> omega
    | rev e he =>
      refine ⟨bump g e (-1), ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = e
        · subst j
          have he1 := hhead e fresh
          simp only [bump, if_true, ok]
          exact ⟨by omega, fun hw => by have := (hg e).2 hw; omega⟩
        · simpa [bump, hj] using hg j
      · rw [dot_bump, hscore, Int.neg_one_mul]
        omega
      · intro p
        rw [dot_bump, hdiv, Int.neg_one_mul]
        unfold diff
        omega
      · intro j hj
        have := htail j (fun h => hj (.inr h))
        unfold bump
        split <;> omega
      · intro j hj
        have hne : j ≠ e := by rintro rfl; exact hj (.inl rfl)
        simpa [bump, hne] using hhead j (fun h => hj (.inr h))

theorem Path.cycle (h : D.Path f x x w S) (hf : D.Optimal f) : w ≤ 0 := by
  obtain ⟨g, hg, hscore, hdiv, _⟩ := h.augment hf.1.1
  have hb := hf.2 g ⟨hg, fun p => by rw [hdiv, hf.1.2 p]; omega⟩
  omega

def Residual (D : Network I C A N) (f : Flow C A) (p : N → Int) : Prop :=
  ∀ ⦃x y w⦄, D.Step f x y w → w ≤ p y - p x

/-- The negative maximum gain of a path starting here is a potential.
The score bound on an augmented flow bounds path gains even before
conservation at the endpoints is imposed. -/
theorem potentials (hf : D.Optimal f) : ∃ p, D.Residual f p := by
  let gain (a : N) (u : Int) := ∃ b R, D.Path f a b u R
  have hmax : ∀ a, ∃ u, gain a u ∧ ∀ v, gain a v → v ≤ u := by
    intro a
    refine greatest ((D.customers.items.length : Int) - D.dot f weight) ?_
      ⟨0, a, _, .nil _⟩
    rintro v ⟨b, R, h⟩
    obtain ⟨g, hg, hscore, _⟩ := h.augment hf.1.1
    have := D.score_le hg
    omega
  let m (a : N) := Classical.choose (hmax a)
  have hm (a : N) : gain a (m a) ∧ ∀ v, gain a v → v ≤ m a :=
    Classical.choose_spec (hmax a)
  refine ⟨fun a => -m a, ?_⟩
  intro x y w step
  change w ≤ -m y - -m x
  obtain ⟨b, R, h⟩ := (hm y).1
  by_cases hx : R x
  · obtain ⟨u, v, T, U, h1, h2, he, hn, _⟩ := h.split hx
    have hc := (Path.cons step h1 hn).cycle hf
    have hs := (hm x).2 v ⟨b, U, h2⟩
    omega
  · have hs := (hm x).2 _ ⟨b, _, .cons step h hx⟩
    omega

variable (D) in
def slack (p : N → Int) (v : C) : Int := max 0 (1 - D.diff p (.inl v))

variable {p : N → Int}

theorem free_mono (hf : D.Feasible f) (hp : D.Residual f p) (a : A) :
    p (D.tail (.inr a)) ≤ p (D.head (.inr a)) := by
  have hn := (hf.1 (.inr a)).1
  have h := hp (.fwd (.inr a) (by simp [ok, weight]; omega))
  simp only [weight] at h
  omega

theorem unit_mono (hf : D.Feasible f) (hp : D.Residual f p) (v : C) :
    0 ≤ D.diff p (.inl v) := by
  have h := free_mono hf hp (D.parallel v)
  rw [D.parallel_tail, D.parallel_head] at h
  unfold diff
  omega

theorem terminals_mono (hf : D.Feasible f) (hp : D.Residual f p) (i : I) :
    p (D.src i) ≤ p (D.dst i) := by
  simpa [D.direct_tail, D.direct_head] using free_mono hf hp (D.direct i)

theorem free_tight (hf : D.Feasible f) (hp : D.Residual f p) (a : A) :
    f (.inr a) * D.diff p (.inr a) = 0 := by
  by_cases h : 0 < f (.inr a)
  · have h1 := free_mono hf hp a
    have h2 := hp (.rev (.inr a) h)
    simp only [weight] at h2
    have he : D.diff p (.inr a) = 0 := by unfold diff; omega
    simp [he]
  · have hn := (hf.1 (.inr a)).1
    have he : f (.inr a) = 0 := by omega
    simp [he]

theorem unit_tight (hf : D.Feasible f) (hp : D.Residual f p) (v : C) :
    f (.inl v) * D.diff p (.inl v) + D.slack p v = f (.inl v) := by
  have hn := (hf.1 (.inl v)).1
  have hu := (hf.1 (.inl v)).2 rfl
  by_cases h : 0 < f (.inl v)
  · have hr := hp (.rev (.inl v) h)
    have he : f (.inl v) = 1 := by omega
    rw [he, Int.one_mul]
    simp only [weight] at hr
    unfold slack diff
    omega
  · have he : f (.inl v) = 0 := by omega
    have hr := hp (.fwd (.inl v) (by simp [ok, weight, he]))
    simp only [weight] at hr
    rw [he, Int.zero_mul]
    unfold slack diff
    omega

/-- The exact dual identity. Each labelled sink and source appears once
in the balance test, without a pairing condition on the flow. -/
theorem dual (hf : D.Feasible f) (hp : D.Residual f p) :
    D.dot f weight = D.terminals p + total D.customers.items (D.slack p) := by
  rw [D.score, ← hf.2 p]
  unfold dot
  simp only [free_tight hf hp, total_zero, Int.add_zero]
  rw [← total_add]
  exact total_eq (fun v _ => (unit_tight hf hp v).symm)

/-! ## Counting levels and defining the bins -/

theorem count_pos {l : List α} {P : α → Prop} {a : α} (ha : a ∈ l) (hp : P a) :
    1 ≤ count l P := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    change 1 ≤ total _ _
    rw [total_cons]
    rcases List.mem_cons.mp ha with rfl | hm
    · have hn := (count_bounds bs P).1
      unfold count at hn
      rw [show ind (P _) = 1 by simp [ind, hp]]
      omega
    · have hh := ih hm
      unfold count at hh
      have hn : 0 ≤ ind (P b) := by unfold ind; split <;> omega
      omega

/-- Count the levels of one label in a finite list. The bound holds for
every selection of distinct levels. It is exact if the interval is covered. -/
theorem interval_count (L : List Int) (hL : L.Nodup) (a b : Int) (hab : a ≤ b) :
    count L (fun j => a < j ∧ j ≤ b) ≤ b - a ∧
    ((∀ j, a < j → j ≤ b → j ∈ L) →
      count L (fun j => a < j ∧ j ≤ b) = b - a) := by
  suffices aux : ∀ k : Nat, ∀ t : Int, t - a = (k : Int) →
      count L (fun j => a < j ∧ j ≤ t) ≤ t - a ∧
      ((∀ j, a < j → j ≤ t → j ∈ L) →
        count L (fun j => a < j ∧ j ≤ t) = t - a) from
    aux (b - a).toNat b (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht
    have he : count L (fun j => a < j ∧ j ≤ t) = 0 := by
      unfold count
      rw [← total_zero L]
      apply total_eq
      intro j _
      have hn : ¬ (a < j ∧ j ≤ t) := by omega
      simp [ind, hn]
    exact ⟨by omega, fun _ => by omega⟩
  | succ k ih =>
    intro t ht
    have hs : count L (fun j => a < j ∧ j ≤ t) =
        count L (fun j => a < j ∧ j ≤ t - 1) + count L (fun j => j = t) := by
      unfold count
      rw [← total_add]
      apply total_eq
      intro j _
      unfold ind
      split <;> split <;> split <;> omega
    have hu := count_unique hL (fun j => j = t) (fun _ _ h1 h2 => h1.trans h2.symm)
    obtain ⟨h1, h2⟩ := ih (t - 1) (by omega)
    refine ⟨by omega, ?_⟩
    intro hcov
    have hc := h2 (fun j h1' h2' => hcov j h1' (by omega))
    have hp := count_pos (P := fun j => j = t) (hcov t (by omega) (by omega)) rfl
    omega

theorem distinct_cover (l : List α) : ∃ L : List α, L.Nodup ∧ ∀ a, a ∈ l → a ∈ L := by
  induction l with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨L, hL, hc⟩ := ih
    by_cases hx : x ∈ L
    · refine ⟨L, hL, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact hx
      · exact hc _ h
    · refine ⟨x :: L, List.nodup_cons.mpr ⟨hx, hL⟩, ?_⟩
      intro a ha
      exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (hc a))

variable (D)

def exceptional (p : N → Int) (v : C) : Prop := 0 < D.slack p v
def rank (p : N → Int) (v : C) : Int := p (D.head (.inl v))
def bin (p : N → Int) (j : Int) (v : C) : Prop := ¬D.exceptional p v ∧ D.rank p v = j
def active (p : N → Int) (j : Int) (i : I) : Prop :=
  p (D.src i) < j ∧ j ≤ p (D.dst i)
def capacity (p : N → Int) (j : Int) : Int := count D.labels.items (D.active p j)
def Covers (p : N → Int) (L : List Int) : Prop :=
  (∀ v, D.rank p v ∈ L) ∧ ∀ i j, D.active p j i → j ∈ L

/-- A finite support covering all customers and all nonzero capacities. -/
theorem cover_exists (p : N → Int) : ∃ L, L.Nodup ∧ D.Covers p L := by
  let ints (i : I) := (List.range (p (D.dst i) - p (D.src i)).toNat).map
    (fun n : Nat => p (D.src i) + (n : Int) + 1)
  obtain ⟨L, hL, hcov⟩ := distinct_cover
    ((D.customers.items.map (D.rank p)) ++ D.labels.items.flatMap ints)
  refine ⟨L, hL, fun v => hcov _ (List.mem_append.mpr (.inl
    (List.mem_map.mpr ⟨v, D.customers.full v, rfl⟩))), ?_⟩
  intro i j hj
  apply hcov
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨i, D.labels.full i, ?_⟩
  unfold active at hj
  exact List.mem_map.mpr ⟨(j - p (D.src i) - 1).toNat,
    List.mem_range.mpr (by omega), by omega⟩

theorem partition (p : N → Int) {L : List Int} (hL : D.Covers p L) (v : C) :
    (D.exceptional p v ∧ ∀ j, ¬D.bin p j v) ∨
    (¬D.exceptional p v ∧ ∃ j, j ∈ L ∧ D.bin p j v ∧ ∀ k, D.bin p k v → k = j) := by
  by_cases h : D.exceptional p v
  · exact .inl ⟨h, fun _ hj => hj.1 h⟩
  · exact .inr ⟨h, _, hL.1 v, ⟨h, rfl⟩, fun _ hk => hk.2.symm⟩

theorem capacity_bounds (p : N → Int) (j : Int) :
    0 ≤ D.capacity p j ∧ D.capacity p j ≤ D.labels.items.length :=
  count_bounds _ _

theorem inactive_zero (p : N → Int) {L : List Int} (hL : D.Covers p L) {j : Int}
    (hj : j ∉ L) : D.capacity p j = 0 := by
  unfold capacity count
  rw [← total_zero D.labels.items]
  exact total_eq fun i _ => by
    have hn : ¬D.active p j i := fun h => hj (hL.2 i _ h)
    simp [ind, hn]

variable {D}

theorem capacity_sum (hf : D.Feasible f) (hp : D.Residual f p)
    {L : List Int} (hL : L.Nodup) :
    total L (D.capacity p) ≤ D.terminals p ∧
    (D.Covers p L → total L (D.capacity p) = D.terminals p) := by
  have hs : total L (D.capacity p) =
      total D.labels.items (fun i => count L (fun j => D.active p j i)) :=
    total_swap L D.labels.items (fun j i => ind (D.active p j i))
  rw [hs]
  constructor
  · exact total_le fun i _ => (interval_count L hL _ _ (terminals_mono hf hp i)).1
  · intro hcov
    exact total_eq fun i _ =>
      (interval_count L hL _ _ (terminals_mono hf hp i)).2
        (fun j h1 h2 => hcov.2 i j ⟨h1, h2⟩)

/-- The budget applies even if the chosen finite list includes empty bins. -/
theorem budget (hf : D.Feasible f) (hp : D.Residual f p)
    {L : List Int} (hL : L.Nodup) :
    count D.customers.items (D.exceptional p) + total L (D.capacity p) ≤ D.dot f weight := by
  have hz : count D.customers.items (D.exceptional p) ≤
      total D.customers.items (D.slack p) := by
    apply total_le
    intro v _
    have hn : 0 ≤ D.slack p v := Int.le_max_left _ _
    unfold ind exceptional
    split <;> omega
  have hcap := (capacity_sum hf hp hL).1
  rw [dual hf hp]
  omega

/-! ## From the original visits to the fit inequality -/

/-- Tie-breaking only matters inside a strongly connected component. -/
def Earlier (R : C → C → Prop) (num : C → Nat) (u v : C) : Prop :=
  R u v ∧ (¬R v u ∨ num u < num v)

theorem earlier_irrefl (R : C → C → Prop) (num : C → Nat) (u : C) :
    ¬ Earlier R num u u := by
  rintro ⟨h, hn | hn⟩
  · exact hn h
  · omega

theorem earlier_trans {R : C → C → Prop} {num : C → Nat}
    (tr : ∀ u v w, R u v → R v w → R u w) {u v w : C}
    (h : Earlier R num u v) (k : Earlier R num v w) : Earlier R num u w := by
  refine ⟨tr _ _ _ h.1 k.1, ?_⟩
  by_cases hw : R w u
  · have hu := h.2.resolve_left (fun hn => hn (tr _ _ _ k.1 hw))
    have hv := k.2.resolve_left (fun hn => hn (tr _ _ _ hw h.1))
    exact .inr (Nat.lt_trans hu hv)
  · exact .inl hw

theorem earlier_comparable {R : C → C → Prop} {num : C → Nat}
    (numbering : ∀ u v, R u v → R v u → num u = num v → u = v)
    {u v : C} (h : R u v ∨ R v u) :
    u = v ∨ Earlier R num u v ∨ Earlier R num v u := by
  by_cases huv : R u v
  · by_cases hvu : R v u
    · by_cases he : num u = num v
      · exact .inl (numbering u v huv hvu he)
      · by_cases ht : num u < num v
        · exact .inr (.inl ⟨huv, .inr ht⟩)
        · exact .inr (.inr ⟨hvu, .inr (by omega)⟩)
    · exact .inr (.inl ⟨huv, .inl hvu⟩)
  · exact .inr (.inr ⟨h.resolve_left huv, .inl huv⟩)

theorem comparable_on_list {R : C → C → Prop} {l : List C} (h : l.Pairwise R)
    {u v : C} (hu : u ∈ l) (hv : v ∈ l) : u = v ∨ R u v ∨ R v u := by
  induction l with
  | nil => simp at hu
  | cons x xs ih =>
    obtain ⟨hx, hr⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hu with rfl | hu2 <;>
      rcases List.mem_cons.mp hv with rfl | hv2
    · exact .inl rfl
    · exact .inr (.inl (hx _ hv2))
    · exact .inr (.inr (hx _ hu2))
    · exact ih hr hu2 hv2

variable (D)

def FreeArc (u v : N) : Prop := ∃ a, D.tail (.inr a) = u ∧ D.head (.inr a) = v

/-- The arcs used in the proof are precisely the reachability arcs for
entering, leaving and moving forward in the tie-broken order. -/
structure OrderedArcs (R : C → C → Prop) (num : C → Nat) (a b : I → C) : Prop where
  numbering : ∀ u v, R u v → R v u → num u = num v → u = v
  enter : ∀ i v, R (a i) v → D.FreeArc (D.src i) (D.tail (.inl v))
  leave : ∀ i v, R v (b i) → D.FreeArc (D.head (.inl v)) (D.dst i)
  move : ∀ u v, Earlier R num u v → D.FreeArc (D.head (.inl u)) (D.tail (.inl v))

/-- All sampled customers in the class are covered by their original visits.
The visits, extended at both ends by the labelled endpoints, are in
reachability order. Repeating the endpoints is harmless for reflexive R.
R is interpreted on customers but can include paths via other vertices. -/
def Represented (X : C → Prop) : Prop :=
  ∃ (R : C → C → Prop) (num : C → Nat) (a b : I → C) (visit : I → List C),
    D.OrderedArcs R num a b ∧
    (∀ v, X v → ∃ i, v ∈ visit i) ∧
    ∀ i, (a i :: (visit i ++ [b i])).Pairwise R

variable {D}

theorem FreeArc.mono {u v : N} (h : D.FreeArc u v) (hf : D.Feasible f)
    (hp : D.Residual f p) : p u ≤ p v := by
  obtain ⟨a, rfl, rfl⟩ := h
  exact free_mono hf hp a

theorem rank_increases {u v : C}
    (h : D.FreeArc (D.head (.inl u)) (D.tail (.inl v)))
    (hf : D.Feasible f) (hp : D.Residual f p)
    (hn : ¬D.exceptional p v) : D.rank p u < D.rank p v := by
  have hm := h.mono hf hp
  unfold exceptional slack diff at hn
  unfold rank
  omega

theorem within_active {i : I} {v : C} {j : Int}
    (h₁ : D.FreeArc (D.src i) (D.tail (.inl v)))
    (h₂ : D.FreeArc (D.head (.inl v)) (D.dst i))
    (hf : D.Feasible f) (hp : D.Residual f p)
    (hb : D.bin p j v) : D.active p j i := by
  obtain ⟨hn, rfl⟩ := hb
  have hm := h₁.mono hf hp
  unfold exceptional slack diff at hn
  exact ⟨by unfold rank; omega, h₂.mono hf hp⟩

/-- Each original label has at most one hit of a given rank. Pairwise
comparability avoids the need to sort the visits explicitly. -/
theorem fit (hf : D.Feasible f) (hp : D.Residual f p)
    {X : C → Prop} (hx : D.Represented X) (j : Int) :
    count D.customers.items (fun v => X v ∧ D.bin p j v) ≤ D.capacity p j := by
  obtain ⟨R, num, a, b, visit, arcs, cover, ordered⟩ := hx
  let hit (i : I) (v : C) := v ∈ visit i ∧ D.bin p j v
  have one (i : I) : count D.customers.items (hit i) ≤ ind (D.active p j i) := by
    obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp (ordered i)
    obtain ⟨hchain, _, hlast⟩ := List.pairwise_append.mp hrest
    by_cases ha : D.active p j i
    · rw [show ind (D.active p j i) = 1 by simp [ind, ha]]
      apply count_unique D.customers.unique
      intro u v hu hv
      rcases comparable_on_list hchain hu.1 hv.1 with h | h
      · exact h
      rcases earlier_comparable arcs.numbering h with h | h | h
      · exact h
      · have hh := rank_increases (arcs.move u v h) hf hp hv.2.1
        rw [hu.2.2, hv.2.2] at hh
        omega
      · have hh := rank_increases (arcs.move v u h) hf hp hu.2.1
        rw [hu.2.2, hv.2.2] at hh
        omega
    · have hn : ∀ v, ¬ hit i v := by
        intro v hv
        have h1 := arcs.enter i v (hfirst v (List.mem_append.mpr (.inl hv.1)))
        have h2 := arcs.leave i v (hlast v hv.1 (b i) (by simp))
        exact ha (within_active h1 h2 hf hp hv.2)
      simp [count, ind, hn, ha]
  have bound : count D.customers.items (fun v => X v ∧ D.bin p j v) ≤
      total D.customers.items (fun v => count D.labels.items (fun i => hit i v)) := by
    apply total_le
    intro v _
    unfold ind
    split
    · next h =>
      obtain ⟨i, hi⟩ := cover v h.1
      exact count_pos (D.labels.full i) ⟨hi, h.2⟩
    · exact (count_bounds _ _).1
  have hs : total D.labels.items (fun i => count D.customers.items (hit i)) =
      total D.customers.items (fun v => count D.labels.items (fun i => hit i v)) :=
    total_swap D.labels.items D.customers.items (fun i v => ind (hit i v))
  rw [← hs] at bound
  exact Int.le_trans bound (total_le fun i _ => one i)

/-- Section 7.1. The flow, potential, and finite list of ranks are chosen
before the universal quantifier over samples. All capacities and bin
memberships are functions of the fixed network and that potential. -/
theorem integral_ranks (D : Network I C A N) :
    ∃ f p L, D.Optimal f ∧ D.Residual f p ∧ L.Nodup ∧ D.Covers p L ∧
      (∀ v, (D.exceptional p v ∧ ∀ j, ¬D.bin p j v) ∨
        (¬D.exceptional p v ∧ ∃ j, j ∈ L ∧ D.bin p j v ∧ ∀ k, D.bin p k v → k = j)) ∧
      (∀ j, 0 ≤ D.capacity p j ∧ D.capacity p j ≤ D.labels.items.length) ∧
      (∀ j, j ∉ L → D.capacity p j = 0) ∧
      count D.customers.items (D.exceptional p) + total L (D.capacity p) ≤ D.dot f weight ∧
      ∀ X, D.Represented X → ∀ j,
        count D.customers.items (fun v => X v ∧ D.bin p j v) ≤ D.capacity p j := by
  obtain ⟨f, hf⟩ := D.optimal_exists
  obtain ⟨p, hp⟩ := potentials hf
  obtain ⟨L, hL, hc⟩ := D.cover_exists p
  exact ⟨f, p, L, hf, hp, hL, hc, D.partition p hc, D.capacity_bounds p,
    fun _ => D.inactive_zero p hc, budget hf.1 hp hL, fun _ => fit hf.1 hp⟩

end Network
end
end Gap.Ranks
