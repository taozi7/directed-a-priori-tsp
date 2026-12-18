import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6. Reachability in a region

Cells are numbered from zero. Cell `j` joins boundaries `j` and `j + 1`.
A step is a relation on labels, and a path may change labels at each step.
`F` and `H` are represented by their membership predicates. The results
apply to every stable interval, including maximal ones.
-/

namespace Gap.Tracks

variable {I V : Type}

/-- A path in the layered graph from boundary `s`, label `i`. -/
inductive Reach (A : Nat → I → I → Prop) (s : Nat) (i : I) : Nat → I → Prop
  | refl : Reach A s i s i
  | step {t : Nat} {h k : I} : Reach A s i t h → A t h k → Reach A s i (t + 1) k

variable {A : Nat → I → I → Prop} {s t j m : Nat} {i h k : I}

theorem Reach.trans (p : Reach A s i t h) (q : Reach A t h j k) : Reach A s i j k := by
  induction q with
  | refl => exact p
  | step _ e ih => exact .step ih e

theorem Reach.le (p : Reach A s i t h) : s ≤ t := by
  induction p with
  | refl => exact Nat.le_refl _
  | step _ _ ih => exact Nat.le.step ih

/-- Identities are allowed on skipped cells and on long cells as well. -/
def IdSteps (A : Nat → I → I → Prop) : Prop := ∀ t i, A t i i

theorem waitSteps (idA : IdSteps A) (st : s ≤ t) (i : I) : Reach A s i t i := by
  induction st with
  | refl => exact .refl
  | step _ ih => exact .step ih (idA _ _)

def F (A : Nat → I → I → Prop) (j : Nat) (i a : I) : Prop := Reach A 0 a j i

def H (A : Nat → I → I → Prop) (m j : Nat) (i a : I) : Prop := Reach A j i m a

theorem F_self (idA : IdSteps A) (j : Nat) (i : I) : F A j i i :=
  waitSteps idA (Nat.zero_le j) i

theorem H_self (idA : IdSteps A) (jm : j ≤ m) (i : I) : H A m j i i :=
  waitSteps idA jm i

theorem F_mono (idA : IdSteps A) (st : s ≤ t) (i a : I) : F A s i a → F A t i a :=
  fun p => Reach.trans p (waitSteps idA st i)

theorem H_anti (idA : IdSteps A) (st : s ≤ t) (i a : I) : H A m t i a → H A m s i a :=
  fun p => Reach.trans (waitSteps idA st i) p

def Stable (A : Nat → I → I → Prop) (m j : Nat) : Prop :=
  ∀ i, F A j i = F A (j + 1) i ∧ H A m j i = H A m (j + 1) i

def Same (A : Nat → I → I → Prop) (m j : Nat) (i h : I) : Prop :=
  F A j i = F A j h ∧ H A m j i = H A m j h

theorem Same.equivalence (A : Nat → I → I → Prop) (m j : Nat) : Equivalence (Same A m j) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun p => ⟨p.1.symm, p.2.symm⟩,
    fun p q => ⟨p.1.trans q.1, p.2.trans q.2⟩⟩

theorem stable_interval (st : s ≤ t)
    (stable : ∀ j, s ≤ j → j < t → Stable A m j) (i : I) :
    F A s i = F A t i ∧ H A m s i = H A m t i := by
  induction st with
  | refl => exact ⟨rfl, rfl⟩
  | @step u su ih =>
    have p := ih (fun j a b => stable j a (Nat.lt_succ_of_lt b))
    have q := stable u su (Nat.lt_succ_self u) i
    exact ⟨p.1.trans q.1, p.2.trans q.2⟩

theorem same_on_interval (st : s ≤ t)
    (stable : ∀ j, s ≤ j → j < t → Stable A m j) (i h : I) :
    Same A m s i h ↔ Same A m t i h := by
  have p := stable_interval st stable i
  have q := stable_interval st stable h
  unfold Same
  rw [p.1, p.2, q.1, q.2]

theorem Stable.step (stable : Stable A m j) (e : A j i h) :
    (∀ a, F A j i a → F A j h a) ∧ (∀ a, H A m j h a → H A m j i a) := by
  constructor
  · intro a p
    rw [(stable h).1]
    exact Reach.step p e
  · intro a p
    rw [(stable h).2] at p
    exact Reach.trans (.step .refl e) p

theorem Stable.switch (stable : Stable A m j) (e : A j i h) (e' : A j h i) :
    Same A m j i h :=
  ⟨funext fun a => propext ⟨(stable.step e).1 a, (stable.step e').1 a⟩,
   funext fun a => propext ⟨(stable.step e').2 a, (stable.step e).2 a⟩⟩

/-- The threshold graph is restricted to vertices in `U`, including both endpoints. -/
inductive Local (U : V → Prop) (short : V → V → Prop) (a : V) : V → Prop
  | refl : U a → Local U short a a
  | step {x y : V} : Local U short a x → U y → short x y → Local U short a y

structure Cell (I V : Type) where
  member : V → Prop
  visits : I → Prop
  first : I → V
  last : I → V
  short : V → V → Prop
  ordinary : Prop
  endpoints : ∀ i, visits i → member (first i) ∧ member (last i) ∧ short (first i) (last i)
  diagonal : ∀ x, short x x

def Cell.candidate (c : Cell I V) (i : I) (x : V) : Prop :=
  c.visits i ∧ c.member x ∧ c.short (c.first i) x ∧ c.short x (c.last i)

def Cell.U (c : Cell I V) (x : V) : Prop := ∃ i, c.candidate i x

def Cell.allowed (c : Cell I V) (i h : I) : Prop :=
  i = h ∨ (c.ordinary ∧ c.visits i ∧ c.visits h ∧ Local c.U c.short (c.first i) (c.last h))

def steps (cells : Nat → Cell I V) (j : Nat) : I → I → Prop := (cells j).allowed

theorem steps_id (cells : Nat → Cell I V) : IdSteps (steps cells) :=
  fun _ _ => Or.inl rfl

variable {c : Cell I V} {x : V} {cells : Nat → Cell I V}

theorem Cell.first_mem (p : c.visits i) : c.U (c.first i) :=
  ⟨i, p, (c.endpoints i p).1, c.diagonal _, (c.endpoints i p).2.2⟩

theorem Cell.last_mem (p : c.visits i) : c.U (c.last i) :=
  ⟨i, p, (c.endpoints i p).2.1, (c.endpoints i p).2.2, c.diagonal _⟩

theorem Cell.overlap (ord : c.ordinary) (p : c.candidate i x) (q : c.candidate h x) :
    c.allowed i h :=
  Or.inr ⟨ord, p.1, q.1, .step (.step (.refl (Cell.first_mem p.1)) ⟨i, p⟩ p.2.2.1)
    (Cell.last_mem q.1) q.2.2.2⟩

/-- Lemma 6.3(ii), also applicable when `h` is the actual track of a sample. -/
theorem overlap_same (stable : Stable (steps cells) m j) (ord : (cells j).ordinary)
    (p : (cells j).candidate i x) (q : (cells j).candidate h x) :
    Same (steps cells) m j i h :=
  stable.switch (Cell.overlap ord p q) (Cell.overlap ord q p)

def classUnion (cells : Nat → Cell I V) (m j : Nat) (i : I) (x : V) : Prop :=
  ∃ h, Same (steps cells) m j i h ∧ (cells j).candidate h x

theorem disjoint_class_unions (stable : Stable (steps cells) m j) (ord : (cells j).ordinary)
    (diff : ¬ Same (steps cells) m j i h) (p : classUnion cells m j i x) :
    ¬ classUnion cells m j h x := by
  rintro ⟨b, hb, pb⟩
  obtain ⟨a, ha, pa⟩ := p
  have E := Same.equivalence (steps cells) m j
  exact diff (E.trans ha (E.trans (overlap_same stable ord pa pb) (E.symm hb)))

/-! ## Simple paths in a cell -/

/-- The list records the tail of every edge. Its length is the number of edges. -/
inductive Walk (U : V → Prop) (short : V → V → Prop) : V → List V → V → Prop
  | nil {x : V} : U x → Walk U short x [] x
  | cons {x z y : V} {xs : List V} :
      U x → short x z → Walk U short z xs y → Walk U short x (x :: xs) y

variable {U : V → Prop} {short : V → V → Prop} {y z : V} {xs : List V}

theorem Walk.snoc (w : Walk U short x xs y) (hz : U z) (e : short y z) :
    Walk U short x (xs ++ [y]) z := by
  induction w with
  | nil hx => exact .cons hx e (.nil hz)
  | cons hx hy _ ih => exact .cons hx hy (ih e)

theorem Local.walk (p : Local U short x y) : ∃ xs, Walk U short x xs y := by
  induction p with
  | refl hx => exact ⟨[], .nil hx⟩
  | step _ hy e ih =>
    obtain ⟨xs, w⟩ := ih
    exact ⟨_, w.snoc hy e⟩

theorem Walk.mem (w : Walk U short x xs y) (hz : z ∈ xs) : U z := by
  induction w with
  | nil => contradiction
  | cons hx _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | h'
    · exact hx
    · exact ih h'

theorem Walk.from_mem (w : Walk U short x xs y) (hz : z ∈ xs) :
    ∃ ys, ys.Sublist xs ∧ Walk U short z ys y := by
  induction w with
  | nil => contradiction
  | cons hx e tail ih =>
    rcases List.mem_cons.mp hz with rfl | h'
    · exact ⟨_, List.Sublist.refl _, .cons hx e tail⟩
    · obtain ⟨ys, hs, hw⟩ := ih h'
      exact ⟨ys, hs.cons _, hw⟩

/-- Erase a loop whenever the initial vertex occurs again before the last edge. -/
theorem Walk.simplify (w : Walk U short x xs y) :
    ∃ ys, ys.Nodup ∧ Walk U short x ys y := by
  induction w with
  | nil hx => exact ⟨[], List.nodup_nil, .nil hx⟩
  | @cons x z y xs hx e _ ih =>
    obtain ⟨ys, nd, hw⟩ := ih
    by_cases h : x ∈ ys
    · obtain ⟨zs, sub, w'⟩ := hw.from_mem h
      exact ⟨zs, sub.nodup nd, w'⟩
    · exact ⟨x :: ys, List.nodup_cons.mpr ⟨h, nd⟩, .cons hx e hw⟩

theorem Walk.take (w : Walk U short x xs y) {k : Nat} (le : k ≤ xs.length) :
    ∃ z, Walk U short x (xs.take k) z := by
  induction w generalizing k with
  | nil hx => exact ⟨_, by simpa using Walk.nil (short := short) hx⟩
  | cons hx e _ ih =>
    cases k with
    | zero => exact ⟨_, .nil hx⟩
    | succ k =>
      obtain ⟨z, hz⟩ := ih (Nat.le_of_succ_le_succ le)
      exact ⟨z, .cons hx e hz⟩


/-! ## The decomposition in Lemma 6.1 -/

/-- Count decreases, using block index zero before the first customer. -/
def decreases (f : V → Nat) (a : Nat) : List V → Nat
  | [] => 0
  | x :: xs => (if f x < a then 1 else 0) + decreases f (f x) xs

def ordered (f : V → Nat) (xs : List V) : Prop :=
  xs.Pairwise (fun x y => f x ≤ f y)

private theorem decreases_triangle (f : V → Nat) (a b : Nat) (xs : List V) :
    decreases f a xs ≤ (if b < a then 1 else 0) + decreases f b xs := by
  cases xs with
  | nil => simp [decreases]
  | cons x xs =>
    simp only [decreases]
    split <;> split <;> split <;> omega

/-- Shortcutting any subsequence cannot increase the backward-arc count. -/
theorem shortcut_decreases (f : V → Nat) {ys xs : List V} (sub : ys.Sublist xs) (a : Nat) :
    decreases f a ys ≤ decreases f a xs := by
  induction sub generalizing a with
  | slnil => exact Nat.le_refl _
  | cons x _ ih =>
    rw [decreases]
    exact Nat.le_trans (decreases_triangle _ _ _ _) (Nat.add_le_add_left (ih (f x)) _)
  | cons₂ x _ ih =>
    rw [decreases, decreases]
    exact Nat.add_le_add_left (ih (f x)) _

private theorem split_runs (f : V → Nat) (xs : List V) (a : Nat) :
    ∃ ys : List V, ∃ tail : List (List V), ys ++ tail.flatten = xs ∧
      (∀ y ∈ ys, a ≤ f y) ∧ ordered f ys ∧ (∀ r ∈ tail, r ≠ [] ∧ ordered f r) ∧
      tail.length = decreases f a xs := by
  induction xs generalizing a with
  | nil => exact ⟨[], [], by simp [ordered, decreases]⟩
  | cons x xs ih =>
    obtain ⟨ys, tail, eq, bound, ord, all, size⟩ := ih (f x)
    have head : ordered f (x :: ys) := List.pairwise_cons.mpr ⟨bound, ord⟩
    by_cases back : f x < a
    · refine ⟨[], (x :: ys) :: tail, by simp [eq], by simp, by simp [ordered], ?_, ?_⟩
      · intro r h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨by simp, head⟩
        · exact all _ h
      · simp [size, decreases, back, Nat.add_comm]
    · refine ⟨x :: ys, tail, by simp [eq], ?_, head, all, by simp [size, decreases, back]⟩
      intro y h
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · exact Nat.le_trans (Nat.le_of_not_gt back) (bound _ h)

/-- Splitting at strict decreases yields disjoint nonempty ordered runs.
The equality after flattening records both order and multiplicity. -/
theorem ordered_runs (f : V → Nat) (xs : List V) :
    ∃ runs : List (List V), runs.flatten = xs ∧
      (∀ r ∈ runs, r ≠ [] ∧ ordered f r) ∧ runs.length ≤ decreases f 0 xs + 1 := by
  obtain ⟨ys, tail, eq, _, ord, all, size⟩ := split_runs f xs 0
  by_cases h : ys = []
  · subst ys
    exact ⟨tail, eq, all, by omega⟩
  · refine ⟨ys :: tail, eq, ?_, by simp [size]⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h'
    · exact ⟨h, ord⟩
    · exact all _ h'

private theorem filter_front (f : V → Nat) (k : Nat) {xs : List V}
    (ord : ordered f xs) (lower : ∀ x ∈ xs, k ≤ f x) :
    ∃ tail, xs.filter (fun v => decide (f v = k)) ++ tail = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    have head := lower x (by simp)
    obtain ⟨bound, rest⟩ := List.pairwise_cons.mp ord
    by_cases eq : f x = k
    · obtain ⟨tail, ht⟩ := ih rest (fun v hv => lower _ (List.mem_cons_of_mem _ hv))
      exact ⟨tail, by simp [List.filter_cons, eq, ht]⟩
    · have none : (x :: xs).filter (fun v => decide (f v = k)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp ha with rfl | ha
        · exact eq
        · have := bound a ha
          omega
      exact ⟨x :: xs, by rw [none, List.nil_append]⟩

/-- Each nonempty intersection with a fixed region is a contiguous track. -/
theorem region_contiguous (f : V → Nat) (k : Nat) {xs : List V} (ord : ordered f xs) :
    (xs.filter (fun v => decide (f v = k))).IsInfix xs := by
  induction xs with
  | nil => exact ⟨[], [], rfl⟩
  | cons x xs ih =>
    obtain ⟨bound, rest⟩ := List.pairwise_cons.mp ord
    by_cases eq : f x = k
    · obtain ⟨tail, ht⟩ := filter_front f k rest (by rw [← eq]; exact bound)
      exact ⟨[], tail, by simp [List.filter_cons, eq, ht]⟩
    · obtain ⟨before, after, ht⟩ := ih rest
      exact ⟨x :: before, after, by simp [List.filter_cons, eq, ht]⟩

/-- The cell and region indices refine the nondecreasing block order. -/
theorem track_order {block cell reg : V → Nat} {xs : List V} (ord : ordered block xs)
    (hc : ∀ x y, block x ≤ block y → cell x ≤ cell y)
    (hr : ∀ x y, block x ≤ block y → reg x ≤ reg y) (k : Nat) :
    let track := xs.filter (fun v => decide (reg v = k))
    track.IsInfix xs ∧ ordered cell track :=
  ⟨region_contiguous reg k (ord.imp (fun h => hr _ _ h)),
   (ord.imp (fun h => hc _ _ h)).filter _⟩

private theorem cut_one (b : Nat) (pos : 0 < b) (xs : List V) :
    ∃ wins : List (List V), wins.flatten.Sublist xs ∧
      (∀ w ∈ wins, w.length = b ∧ w.IsInfix xs) ∧
      xs.length ≤ b * wins.length + (b-1) := by
  by_cases small : xs.length < b
  · exact ⟨[], List.nil_sublist _, by simp, by simp; omega⟩
  · obtain ⟨tail, sub, good, size⟩ := cut_one b pos (xs.drop b)
    refine ⟨xs.take b :: tail, ?_, ?_, ?_⟩
    · rw [List.flatten_cons]
      have keep := sub.append_left (xs.take b)
      rw [List.take_append_drop] at keep
      exact keep
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨List.length_take_of_le (Nat.le_of_not_gt small), (List.take_prefix _ _).isInfix⟩
      · exact ⟨(good w hw).1, (good w hw).2.trans (List.drop_suffix _ _).isInfix⟩
    · rw [List.length_cons, Nat.mul_succ]
      rw [List.length_drop] at size
      omega
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

/-- Disjoint fixed-size windows, each contiguous in its original segment.
Taking `b = 100` loses at most 99 visits per segment, as used twice in §6. -/
theorem cut_windows (b : Nat) (pos : 0 < b) (segments : List (List V)) :
    ∃ wins : List (List V), wins.flatten.Sublist segments.flatten ∧
      (∀ w ∈ wins, w.length = b ∧ ∃ s ∈ segments, w.IsInfix s) ∧
      segments.flatten.length ≤ b * wins.length + (b-1) * segments.length := by
  induction segments with
  | nil => exact ⟨[], List.Sublist.refl _, by simp⟩
  | cons s ss ih =>
    obtain ⟨head, sub₁, good₁, size₁⟩ := cut_one b pos s
    obtain ⟨tail, sub₂, good₂, size₂⟩ := ih
    refine ⟨head ++ tail, ?_, ?_, ?_⟩
    · rw [List.flatten_append, List.flatten_cons]
      exact sub₁.append sub₂
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact ⟨(good₁ w hw).1, s, by simp, (good₁ w hw).2⟩
      · obtain ⟨size, r, mem, sub⟩ := good₂ w hw
        exact ⟨size, r, List.mem_cons_of_mem _ mem, sub⟩
    · rw [List.flatten_cons, List.length_append, List.length_append, List.length_cons,
        Nat.mul_add, Nat.mul_succ]
      omega

/-! ## Change cells and preservation under permutations -/

section Counting
variable [Fintype I]

open Classical in
private noncomputable def width (P : I → Prop) := (Finset.univ.filter P).card

private noncomputable def weight (P : I → I → Prop) := ∑ i, width (P i)

private theorem width_mono {P Q : I → Prop} (sub : ∀ a, P a → Q a) : width P ≤ width Q := by
  classical
  exact Finset.card_le_card (Finset.monotone_filter_right _ sub)

private theorem weight_mono {P Q : I → I → Prop} (sub : ∀ i a, P i a → Q i a) :
    weight P ≤ weight Q :=
  Finset.sum_le_sum fun i _ => width_mono (sub i)

private theorem eq_of_weight_le {P Q : I → I → Prop} (sub : ∀ i a, P i a → Q i a)
    (le : weight Q ≤ weight P) (i : I) : P i = Q i := by
  classical
  have bound : width (Q i) ≤ width (P i) := by
    by_contra hn
    exact (not_lt_of_ge le) (Finset.sum_lt_sum (fun a _ => width_mono (sub a))
      ⟨i, Finset.mem_univ _, lt_of_not_ge hn⟩)
  have eq : Finset.univ.filter (P i) = Finset.univ.filter (Q i) :=
    Finset.eq_of_subset_of_card_le (Finset.monotone_filter_right _ (sub i)) bound
  funext a
  apply propext
  simpa using (show a ∈ Finset.univ.filter (P i) ↔ a ∈ Finset.univ.filter (Q i) by rw [eq])

private theorem weight_lower {P : I → I → Prop} (own : ∀ i, P i i) :
    Fintype.card I ≤ weight P := by
  classical
  have one (i : I) : 1 ≤ width (P i) :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, own i⟩⟩
  simpa [weight] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i))

private theorem weight_upper (P : I → I → Prop) :
    weight P ≤ Fintype.card I * Fintype.card I := by
  classical
  have each (i : I) : width (P i) ≤ Fintype.card I := Finset.card_le_univ _
  simpa [weight] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i))

open Classical in
/-- The change cells among the first `t` cells of a region of size `m`. -/
noncomputable def changes (A : Nat → I → I → Prop) (m t : Nat) : Finset Nat :=
  (Finset.range t).filter fun j => ¬ Stable A m j

private theorem changes_step (idA : IdSteps A) (m j : Nat) :
    (changes A m (j+1)).card + weight (F A j) + weight (H A m (j+1)) ≤
    (changes A m j).card + weight (F A (j+1)) + weight (H A m j) := by
  classical
  have inc : j ≤ j + 1 := Nat.le_succ _
  have f := F_mono idA inc
  have h := H_anti (m := m) idA inc
  have fle := weight_mono f
  have hle := weight_mono h
  have fresh : j ∉ changes A m j := by simp [changes]
  by_cases st : Stable A m j
  · have same : changes A m (j+1) = changes A m j := by
      simp [changes, Finset.range_add_one, Finset.filter_insert, st]
    rw [same]
    omega
  · have more : changes A m (j+1) = insert j (changes A m j) := by
      simp [changes, Finset.range_add_one, Finset.filter_insert, st]
    have strict : weight (F A j) + weight (H A m (j+1)) <
        weight (F A (j+1)) + weight (H A m j) := by
      by_contra hn
      have fbound : weight (F A (j+1)) ≤ weight (F A j) := by omega
      have hbound : weight (H A m j) ≤ weight (H A m (j+1)) := by omega
      exact st (fun i => ⟨eq_of_weight_le f fbound i, (eq_of_weight_le h hbound i).symm⟩)
    rw [more, Finset.card_insert_of_not_mem fresh]
    omega

/-- Sharp count in a region before replacing `r` by its bound `Q`. -/
theorem changes_bound (idA : IdSteps A) (m : Nat) :
    (changes A m m).card ≤ 2 * Fintype.card I * (Fintype.card I - 1) := by
  have telescopes (t : Nat) :
      (changes A m t).card + weight (F A 0) + weight (H A m t) ≤
      weight (F A t) + weight (H A m 0) := by
    induction t with
    | zero => simp [changes]
    | succ j ih =>
      have := changes_step idA m j
      omega
  have lowerF := weight_lower (F_self idA 0)
  have lowerH := weight_lower (H_self idA (Nat.le_refl m))
  have upperF := weight_upper (F A m)
  have upperH := weight_upper (H A m 0)
  have tel := telescopes m
  rw [Nat.mul_sub, Nat.mul_one, Nat.mul_assoc]
  omega

theorem changes_le (idA : IdSteps A) (m Q : Nat) (le : Fintype.card I ≤ Q) :
    (changes A m m).card ≤ 2 * Q^2 := by
  rw [sq, ← Nat.mul_assoc]
  exact (changes_bound idA m).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ le)
    ((Nat.sub_le _ _).trans le))

/-- Lemma 6.3(i). Monotonicity around a permutation forces equalities
because permuting the indices does not change either sum of cardinalities. -/
theorem perm_same (stable : Stable A m j) (σ : Equiv.Perm I) (ok : ∀ i, A j i (σ i)) (i : I) :
    Same A m j i (σ i) := by
  have f : weight (fun i => F A j (σ i)) = weight (F A j) :=
    Equiv.sum_comp σ (fun i => width (F A j i))
  have h : weight (fun i => H A m j (σ i)) = weight (H A m j) :=
    Equiv.sum_comp σ (fun i => width (H A m j i))
  exact ⟨eq_of_weight_le (fun i => (stable.step (ok i)).1) f.le i,
    (eq_of_weight_le (fun i => (stable.step (ok i)).2) h.ge i).symm⟩

end Counting

/-! ## Directed distances on the layered graph -/

/-- No symmetry assumption is used. -/
structure Metric (d : V → V → ℝ) : Prop where
  diag : ∀ x, d x x = 0
  nonneg : ∀ x y, 0 ≤ d x y
  triangle : ∀ x y z, d x z ≤ d x y + d y z

variable {d : V → V → ℝ} {τ η D : ℝ} {Z : Nat → I → V}

/-- The hypotheses obtained from track endpoints, and the ordinary-cell
alternative of Lemma 6.2. Points on skipped tracks are copied literally. -/
structure Region (cells : Nat → Cell I V) (m : Nat) (Z : Nat → I → V)
    (d : V → V → ℝ) (τ η : ℝ) : Prop where
  metric : Metric d
  pos : 0 ≤ τ
  scale : τ ≤ η
  edges : ∀ j, j < m → ∀ x y, (cells j).short x y → d x y ≤ τ
  enter : ∀ j, j < m → ∀ i, (cells j).visits i → d (Z j i) ((cells j).first i) ≤ τ
  leave : ∀ j, j < m → ∀ i, (cells j).visits i → Z (j+1) i = (cells j).last i
  skip : ∀ j, j < m → ∀ i, ¬ (cells j).visits i → Z (j+1) i = Z j i
  ordinary : ∀ j, j < m → (cells j).ordinary → ∀ x y,
    Local (cells j).U (cells j).short x y → d x y ≤ η

variable {N : Nat}

theorem Region.step_cost (r : Region cells m Z d τ η) (jm : j < m) (e : steps cells j i h) :
    d (Z j i) (Z (j+1) h) ≤ τ + η := by
  rcases e with rfl | ⟨ord, vi, vh, walk⟩
  · by_cases vi : (cells j).visits i
    · rw [r.leave j jm i vi]
      exact (r.metric.triangle _ ((cells j).first i) _).trans
        (add_le_add (r.enter j jm i vi)
          ((r.edges j jm _ _ ((cells j).endpoints i vi).2.2).trans r.scale))
    · rw [r.skip j jm i vi, r.metric.diag]
      exact add_nonneg r.pos (r.pos.trans r.scale)
  · rw [r.leave j jm h vh]
    exact (r.metric.triangle _ ((cells j).first i) _).trans
      (add_le_add (r.enter j jm i vi) (r.ordinary j jm ord _ _ walk))

/-- Concatenating allowed steps, including steps between different tracks. -/
theorem Region.path_cost (r : Region cells m Z d τ η) (p : Reach (steps cells) s i t h)
    (tm : t ≤ m) : d (Z s i) (Z t h) ≤ (t : ℝ) * (2*η) - (s : ℝ) * (2*η) := by
  induction p with
  | refl => simp [r.metric.diag]
  | @step t a b _ e ih =>
    have bound := r.step_cost tm e
    have tr := r.metric.triangle (Z s i) (Z t a) (Z (t+1) b)
    have prev := ih (Nat.le_of_succ_le tm)
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [tr, bound, prev, r.scale]

theorem Region.path_le (r : Region cells m Z d τ η) (p : Reach (steps cells) s i t h)
    (tm : t ≤ m) (mn : m ≤ N) : d (Z s i) (Z t h) ≤ 2 * N * η := by
  have pos := r.pos.trans r.scale
  have size : (t : ℝ) ≤ N := Nat.cast_le.mpr (tm.trans mn)
  have bound := mul_le_mul_of_nonneg_right size pos
  have left := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) pos
  linarith only [r.path_cost p tm, bound, left]

/-- `order 0, ..., order q` are chronological tracks. The times can be the
lengths along the restricted reference tour up to each track's start.
The gap between the previous end and next start is at most the elapsed time. -/
theorem short_gap (order : Nat → I) (time : Nat → ℝ) (q : Nat)
    (large : 1 + 4/D < (q : ℝ) + 1) (positive : 0 < D)
    (duration : time q - time 0 ≤ 4)
    (gap : ∀ k, k < q → d (Z m (order k)) (Z 0 (order (k+1))) ≤ time (k+1) - time k) :
    ∃ k, k < q ∧ d (Z m (order k)) (Z 0 (order (k+1))) < D := by
  by_contra fail
  have sep (k : Nat) (hk : k < q) : D ≤ time (k+1) - time k :=
    (le_of_not_gt (fun lt => fail ⟨k, hk, lt⟩)).trans (gap k hk)
  have span (k : Nat) (hk : k ≤ q) : (k : ℝ) * D ≤ time k - time 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith only [sep k hk, ih (Nat.le_of_succ_le hk)]
  have gt : 4 < (q : ℝ) * D := (div_lt_iff₀ positive).mp (by linarith only [large])
  exact (not_lt_of_ge ((span q le_rfl).trans duration)) gt

/-- Lemma 6.3(iii). The two local sample inequalities follow from the track
length bound. `order` may enumerate any `q+1` chronological tracks of the class. -/
theorem large_return (r : Region cells m Z d τ η) (jm : j < m) (mn : m ≤ N)
    (stable : Stable (steps cells) m j) (visit : (cells j).visits i)
    (px : d (Z j i) x ≤ τ) (py : d y ((cells j).last i) ≤ τ)
    (order : Nat → I) (time : Nat → ℝ) (q : Nat)
    (members : ∀ k, k ≤ q → Same (steps cells) m j i (order k))
    (large : 1 + 4/D < (q : ℝ) + 1) (positive : 0 < D)
    (duration : time q - time 0 ≤ 4)
    (gap : ∀ k, k < q → d (Z m (order k)) (Z 0 (order (k+1))) ≤ time (k+1) - time k)
    (small : 4 * N * η + 2 * τ ≤ D) : d y x ≤ 2 * D := by
  obtain ⟨k, hk, jump⟩ := short_gap order time q large positive duration gap
  have back : H (steps cells) m (j+1) i (order k) := by
    rw [← (stable i).2, (members k hk.le).2]
    exact H_self (steps_id cells) jm.le _
  have front : F (steps cells) j i (order (k+1)) := by
    rw [(members (k+1) hk).1]
    exact F_self (steps_id cells) _ _
  have suffixCost := r.path_le back le_rfl mn
  have prefixCost := r.path_le front jm.le mn
  have join₁ := r.metric.triangle y (Z (j+1) i) x
  have join₂ := r.metric.triangle (Z (j+1) i) (Z m (order k)) x
  have join₃ := r.metric.triangle (Z m (order k)) (Z 0 (order (k+1))) x
  have join₄ := r.metric.triangle (Z 0 (order (k+1))) (Z j i) x
  rw [← r.leave j jm i visit] at py
  linarith only [px, py, join₁, join₂, join₃, join₄, prefixCost, suffixCost, jump, small]

/-! ## The long-path alternative, Lemma 6.2 -/

/-- Directed length from `a` through the list to `b`. -/
noncomputable def route (d : V → V → ℝ) (a : V) : List V → V → ℝ
  | [], b => d a b
  | x :: xs, b => d a x + route d x xs b

theorem drop_first (md : Metric d) (a x : V) (xs : List V) (b : V) :
    route d a xs b ≤ d a x + route d x xs b := by
  cases xs with
  | nil => exact md.triangle _ _ _
  | cons y ys =>
    simp only [route]
    linarith only [md.triangle a x y]

theorem route_sublist (md : Metric d) {as bs : List V} (sub : as.Sublist bs) (a b : V) :
    route d a as b ≤ route d a bs b := by
  induction sub generalizing a with
  | slnil => exact le_rfl
  | cons x _ ih =>
    rw [route]
    exact (drop_first md _ _ _ _).trans (add_le_add_left (ih x) _)
  | cons₂ x _ ih =>
    rw [route, route]
    exact add_le_add_left (ih x) _

theorem Walk.cost (md : Metric d) (edges : ∀ x y, short x y → d x y ≤ τ)
    (w : Walk U short x xs y) : route d x xs y ≤ xs.length * τ := by
  induction w with
  | nil => simp [route, md.diag]
  | @cons x z y xs _ e tail ih =>
    rw [route, md.diag, zero_add, List.length_cons, Nat.cast_succ]
    have bound := (drop_first md x z xs y).trans (add_le_add (edges x z e) ih)
    linarith only [bound]

private theorem end_change (md : Metric d) (a b y : V) (xs : List V)
    (used : ∀ v ∈ xs, d v b ≤ τ) (ha : d a b ≤ τ) :
    route d a xs b ≤ route d a xs y + τ := by
  induction xs generalizing a with
  | nil => simp only [route]; linarith only [ha, md.nonneg a y]
  | cons v vs ih =>
    rw [route, route]
    have follow := ih v (fun u h => used u (List.mem_cons_of_mem _ h)) (used v (by simp))
    linarith only [follow]

/-- Changing the entry and exit costs at most two short edges. -/
theorem route_connect (md : Metric d) (a b x y : V) (ne : xs ≠ [])
    (used : ∀ v ∈ xs, d a v ≤ τ ∧ d v b ≤ τ) :
    route d a xs b ≤ 2 * τ + route d x xs y := by
  cases xs with
  | nil => contradiction
  | cons v vs =>
    have entry := used v (by simp)
    have exit := end_change md v b y vs
      (fun u h => (used u (List.mem_cons_of_mem _ h)).2) entry.2
    rw [route, route]
    linarith only [entry.1, exit, md.nonneg x v]

section Selection
variable [Fintype I]

open Classical in
private noncomputable def assigned (c : Cell I V) (i : I) (xs : List V) :=
  xs.filter (fun v => decide (c.candidate i v))

/-- A candidate can qualify on several tracks. Counting all qualifications
gives the pigeonhole estimate without arbitrary tie-breaking. -/
private theorem cover (c : Cell I V) (xs : List V) (h : ∀ x ∈ xs, c.U x) :
    xs.length ≤ ∑ i, (assigned c i xs).length := by
  classical
  induction xs with
  | nil => simp [assigned]
  | cons x xs ih =>
    obtain ⟨j, hj⟩ := h x (by simp)
    have le (i : I) : (assigned c i xs).length ≤ (assigned c i (x :: xs)).length := by
      unfold assigned
      rw [List.filter_cons]
      split <;> simp
    have lt : (assigned c j xs).length < (assigned c j (x :: xs)).length := by
      simp [assigned, List.filter_cons, hj]
    exact Nat.lt_of_le_of_lt (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
      (Finset.sum_lt_sum (fun i _ => le i) ⟨j, Finset.mem_univ _, lt⟩)

private theorem pick (c : Cell I V) (xs : List V) (h : ∀ x ∈ xs, c.U x)
    {k : Nat} (size : Fintype.card I * k ≤ xs.length) (positive : 0 < xs.length) :
    ∃ i : I, ∃ ys : List V, ys.Sublist xs ∧ ys.length = k ∧ ∀ v ∈ ys, c.candidate i v := by
  classical
  have existsI : ∃ i, k ≤ (assigned c i xs).length := by
    by_contra none
    obtain ⟨j, _⟩ := h xs[0] (List.getElem_mem positive)
    have lt (i : I) : (assigned c i xs).length < k := lt_of_not_ge (fun le => none ⟨i, le⟩)
    have strict : (∑ i, (assigned c i xs).length) < ∑ _ : I, k :=
      Finset.sum_lt_sum (fun i _ => (lt i).le) ⟨j, Finset.mem_univ _, lt j⟩
    have bad := (cover c xs h).trans_lt strict
    exact (not_lt_of_ge size) (by simpa using bad)
  obtain ⟨i, enough⟩ := existsI
  have sub := List.take_sublist k (assigned c i xs)
  refine ⟨i, _, sub.trans List.filter_sublist, List.length_take_of_le enough, ?_⟩
  intro v hv
  exact of_decide_eq_true (List.mem_filter.mp (sub.subset hv)).2

/-- There are either `k` distinct insertions on one track of route cost at most
`2τ + Bτ`, or every reachable pair is within `Bτ`. In §6 one uses
`k = 10Ng`, `B = N²`, and `card I ≤ Q`. A sufficiently long loop-erased walk
suffices, so we do not need to choose a shortest path. -/
theorem long_or_short (c : Cell I V) (md : Metric d) (pos : 0 ≤ τ)
    (edges : ∀ x y, c.short x y → d x y ≤ τ)
    (B k : Nat) (longEnough : Fintype.card I * k ≤ B) (bp : 0 < B) (kp : 0 < k) :
    (∃ i : I, ∃ ys : List V, c.visits i ∧ ys.Nodup ∧ ys.length = k ∧
      (∀ v ∈ ys, c.candidate i v) ∧ route d (c.first i) ys (c.last i) ≤ 2*τ + B*τ) ∨
    (∀ x y, Local c.U c.short x y → d x y ≤ B*τ) := by
  classical
  by_cases many : ∃ x y xs, Walk c.U c.short x xs y ∧ xs.Nodup ∧ B ≤ xs.length
  · left
    obtain ⟨x, y, xs, w, nd, le⟩ := many
    obtain ⟨z, pre⟩ := w.take le
    have len := List.length_take_of_le le
    obtain ⟨i, ys, sub, size, used⟩ := pick c (xs.take B) (fun _ hv => pre.mem hv)
      (k := k) (by rw [len]; exact longEnough) (by rw [len]; exact bp)
    have ypos : 0 < ys.length := size.symm ▸ kp
    have ne : ys ≠ [] := by intro eq; simp [eq] at ypos
    have visit := (used ys[0] (List.getElem_mem ypos)).1
    refine ⟨i, ys, visit, sub.nodup ((List.take_sublist _ _).nodup nd), size, used, ?_⟩
    have bound := pre.cost md edges
    rw [len] at bound
    exact (route_connect md _ _ x z ne (fun v hv =>
      ⟨edges _ _ (used v hv).2.2.1, edges _ _ (used v hv).2.2.2⟩)).trans
      (add_le_add_left ((route_sublist md sub x z).trans bound) _)
  · right
    intro x y p
    obtain ⟨_, w⟩ := p.walk
    obtain ⟨xs, nd, w'⟩ := w.simplify
    have len : xs.length ≤ B := le_of_not_gt (fun lt => many ⟨x, y, xs, w', nd, lt.le⟩)
    have bound := route_sublist md (List.nil_sublist xs) x y
    rw [route] at bound
    exact bound.trans ((w'.cost md edges).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) pos))

end Selection

/-! ## Length budgets for disjoint tracks and windows -/

private noncomputable def fromPoint (d : V → V → ℝ) (a : V) : List V → ℝ
  | [] => 0
  | x :: xs => d a x + fromPoint d x xs

/-- Cost of internal edges only, with no depot connections. -/
noncomputable def inside (d : V → V → ℝ) : List V → ℝ
  | [] => 0
  | x :: xs => fromPoint d x xs

private theorem inside_nonneg (md : Metric d) (w : List V) : 0 ≤ inside d w := by
  cases w with
  | nil => exact le_rfl
  | cons x xs =>
    rw [inside]
    induction xs generalizing x with
    | nil => exact le_rfl
    | cons v vs ih => exact add_nonneg (md.nonneg x v) (ih v)

private theorem fromPoint_le (a b : V) (xs ys : List V) {B : ℝ}
    (h : ∀ z, B ≤ route d z ys b) :
    fromPoint d a xs + B ≤ route d a (xs ++ ys) b := by
  induction xs generalizing a with
  | nil => simpa [fromPoint] using h a
  | cons x xs ih =>
    rw [fromPoint, List.cons_append, route, add_assoc]
    exact add_le_add_left (ih x) _

/-- Edge-disjoint segments may be separated by arbitrary gaps in the tour. -/
theorem inside_budget (md : Metric d) (a b : V) {segments : List (List V)}
    (sub : segments.flatten.Sublist xs) :
    (segments.map (inside d)).sum ≤ route d a xs b := by
  apply le_trans _ (route_sublist md sub a b)
  clear sub
  induction segments generalizing a with
  | nil => simpa [route] using md.nonneg a b
  | cons s ss ih =>
    rw [List.map_cons, List.sum_cons, List.flatten_cons]
    cases s with
    | nil => simpa [inside] using ih a
    | cons x vs =>
      rw [inside, List.cons_append, route]
      exact (fromPoint_le x b vs ss.flatten ih).trans
        (le_add_of_nonneg_left (md.nonneg a x))

private theorem keep_short (md : Metric d) (τ : ℝ) (wins : List (List V)) :
    ∃ kept : List (List V), kept.Sublist wins ∧ (∀ w ∈ kept, inside d w ≤ τ) ∧
      ((wins.length : ℝ) - kept.length) * τ ≤ (wins.map (inside d)).sum := by
  induction wins with
  | nil => exact ⟨[], .slnil, by simp⟩
  | cons w ws ih =>
    obtain ⟨kept, sub, h, size⟩ := ih
    by_cases short : inside d w ≤ τ
    · refine ⟨w :: kept, sub.cons₂ _, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact short
        · exact h x hx
      · rw [List.length_cons, List.length_cons, Nat.cast_succ, Nat.cast_succ,
          List.map_cons, List.sum_cons]
        linarith only [size, inside_nonneg md w]
    · refine ⟨kept, sub.cons _, h, ?_⟩
      rw [List.length_cons, Nat.cast_succ, List.map_cons, List.sum_cons]
      linarith only [size, short]

/-- Quantitative version of the heavy-block and large-class window counts.
The segment list records disjoint visits in reference order. The loss budget
is the explicit finite inequality used in place of the paper's small-o terms.
When each segment has short reverse distances, those bounds pass to windows
by the infix conclusion. -/
theorem short_windows (md : Metric d) (o : V) (budget : route d o xs o ≤ 4)
    {segments : List (List V)} (sub : segments.flatten.Sublist xs)
    (pos : 0 < τ) {M : ℝ} (many : M/12 ≤ segments.flatten.length)
    (loss : 99 * (segments.length : ℝ) + 100 * (4/τ) ≤ M/20) :
    ∃ wins : List (List V), wins.flatten.Sublist xs ∧
      (∀ w ∈ wins, w.length = 100 ∧ inside d w ≤ τ ∧ ∃ s ∈ segments, w.IsInfix s) ∧
      M/10000 ≤ wins.length := by
  obtain ⟨ws, cut, good, size⟩ := cut_windows 100 (by decide) segments
  obtain ⟨wins, kept, short, count⟩ := keep_short md τ ws
  refine ⟨wins, kept.flatten.trans (cut.trans sub), ?_, ?_⟩
  · intro w hw
    have p := good w (kept.subset hw)
    exact ⟨p.1, short w hw, p.2⟩
  · have bound := (le_div_iff₀ pos).mpr
      (count.trans ((inside_budget md o o (cut.trans sub)).trans budget))
    have sized : (segments.flatten.length : ℝ) ≤ ↑(100 * ws.length + 99 * segments.length) :=
      Nat.cast_le.mpr size
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at sized
    linarith only [sized, bound, many, loss]

/-- Use one witness track per discarded region. The capacity premise counts
at most `N` cells of at most `4N` samples each per region. -/
theorem discard_budget (md : Metric d) (o : V) (budget : route d o xs o ≤ 4)
    {bad : List (List V)} (sub : bad.flatten.Sublist xs) (pos : 0 < τ)
    (long : ∀ w ∈ bad, τ < inside d w) {lost : Nat}
    (capacity : lost ≤ 4 * N^2 * bad.length) :
    (lost : ℝ) ≤ 16 * (N : ℝ)^2 / τ := by
  have bound := (inside_budget md o o sub).trans budget
  have charge (ws : List (List V)) (h : ∀ w ∈ ws, τ < inside d w) :
      (ws.length : ℝ) * τ ≤ (ws.map (inside d)).sum := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.length_cons, Nat.cast_succ, List.map_cons, List.sum_cons]
      have rest := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
      linarith only [rest, h w (by simp)]
  have size : (lost : ℝ) ≤ ↑(4 * N^2 * bad.length : Nat) := Nat.cast_le.mpr capacity
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at size
  have scaled := mul_le_mul_of_nonneg_left ((charge bad long).trans bound) (sq_nonneg (N : ℝ))
  apply (le_div_iff₀ pos).mpr
  linarith only [mul_le_mul_of_nonneg_right size pos.le, scaled]

/-- Finite retention estimate for the nonheavy branch of Lemma 6.1. -/
theorem retained_visits {M : ℝ} {heavy kept lost : Nat}
    (sample : M/2 ≤ (heavy : ℝ) + kept + lost) (light : (heavy : ℝ) < M/8)
    (discard : (lost : ℝ) ≤ 16 * (N : ℝ)^2 / τ) :
    3*M/8 - 16 * (N : ℝ)^2 / τ ≤ kept := by
  linarith only [sample, light, discard]

end Gap.Tracks
