import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Restoring a sequence of permutations

Section 8. We keep the ambient type fixed, restricting walks to an invariant finite
set of labels. A set of marked source labels counts a transition at most once.
Each member must have a witnessing path. Unmarked uses have no capacity constraint.
-/
namespace Gap.Reset
noncomputable section

variable {α : Type*}

/-- One prescribed permutation, with a reward on its edge from each source.
This includes a reward on a fixed point. -/
structure Step (α : Type*) where
  p : Equiv.Perm α
  w : α → ℝ
  nonneg : ∀ x, 0 ≤ w x

abbrev Tape (α : Type*) := List (Step α)

variable {s u v : Finset α} {l k : Tape α} {t : Step α} {b c : ℝ}

def OnSet (s : Finset α) (p : Equiv.Perm α) := ∀ i, p i ∈ s ↔ i ∈ s

def total (s : Finset α) : Tape α → ℝ
  | [] => 0
  | t :: l => (∑ i ∈ s, t.w i) + total s l

/-- For the induction on subsets, each permutation must preserve the current
domain and the sum at each step must obey the same upper bound. -/
def Valid (s : Finset α) (l : Tape α) (b : ℝ) :=
  ∀ t ∈ l, OnSet s t.p ∧ (∑ i ∈ s, t.w i) ≤ b

/-- A simultaneous family indexed by s. The two functions are its initial and final
positions and the real index is its exact reward. In a cons step, d is the next
position function, m the rewarded sources. A witness i for each x in m identifies
a path to mark. Other paths using the same transition contribute no extra reward. -/
inductive Walk (s : Finset α) : Tape α → (α → α) → (α → α) → ℝ → Prop
  | nil {a z : α → α} (e : ∀ i ∈ s, a i = z i) : Walk s [] a z 0
  | cons {a d z : α → α} {t : Step α} {l : Tape α} {r : ℝ} (m : Finset α)
      (inside : m ⊆ s)
      (move : ∀ i ∈ s, d i = a i ∨ d i = t.p (a i))
      (marked : ∀ x ∈ m, ∃ i ∈ s, a i = x ∧ d i = t.p x)
      (tail : Walk s l d z r) : Walk s (t :: l) a z ((∑ x ∈ m, t.w x) + r)

/-- The error is measured against half the total. -/
def Restores (s : Finset α) (l : Tape α) (e : ℝ) :=
  ∃ r, Walk s l id id r ∧ total s l / 2 - e ≤ r

theorem Walk.append {a d z : α → α} {p q : ℝ}
    (h : Walk s l a d p) (g : Walk s k d z q) : Walk s (l ++ k) a z (p + q) := by
  induction h with
  | @nil f y e =>
    rw [List.nil_append, zero_add]
    cases g with
    | nil e' => exact .nil fun i hi => (e i hi).trans (e' i hi)
    | cons m hm mv mk tail =>
      apply Walk.cons m hm _ _ tail
      · intro i hi
        rw [e i hi]
        exact mv i hi
      · intro x hx
        obtain ⟨i, hi, ei, di⟩ := mk x hx
        exact ⟨i, hi, (e i hi).trans ei, di⟩
  | cons m hm mv mk _ ih =>
    rw [List.cons_append, add_assoc]
    exact .cons m hm mv mk (ih g)

theorem total_append (s : Finset α) (l k : Tape α) :
    total s (l ++ k) = total s l + total s k := by
  induction l <;> simp [total, *, add_assoc]

theorem Valid.append : Valid s (l ++ k) b ↔ Valid s l b ∧ Valid s k b := by
  constructor
  · intro h
    exact ⟨fun t ht => h t (List.mem_append_left _ ht),
      fun t ht => h t (List.mem_append_right _ ht)⟩
  · rintro ⟨hl, hk⟩ t ht
    exact (List.mem_append.mp ht).elim (hl t) (hk t)

theorem Valid.cons : Valid s (t :: l) b ↔
    (OnSet s t.p ∧ (∑ i ∈ s, t.w i) ≤ b) ∧ Valid s l b := by
  simp [Valid]

theorem Restores.append (h : Restores s l b) (g : Restores s k c) :
    Restores s (l ++ k) (b + c) := by
  obtain ⟨p, hp, ep⟩ := h
  obtain ⟨q, hq, eq⟩ := g
  refine ⟨_, hp.append hq, ?_⟩
  rw [total_append]
  linarith

theorem Restores.mono (h : Restores s l b) (le : b ≤ c) : Restores s l c := by
  obtain ⟨p, hp, ep⟩ := h
  exact ⟨p, hp, by linarith⟩

theorem Restores.nil (s : Finset α) : Restores s [] 0 :=
  ⟨0, .nil (fun _ _ => rfl), by simp [total]⟩

theorem discard (h : Valid s [t] b) (hb : 0 ≤ b) : Restores s [t] b := by
  have ht := (Valid.cons.mp h).1.2
  have w : Walk s [t] id id ((∑ x ∈ (∅ : Finset α), t.w x) + 0) :=
    .cons ∅ (by simp) (fun _ _ => Or.inl rfl) (by simp) (.nil fun _ _ => rfl)
  exact ⟨_, w, by simp [total]; linarith⟩

/-! ## Independent restrictions -/

section Split
variable [DecidableEq α]

/-- Run two families in parallel. Only their path indices and marked sources
must be disjoint, and the next position function is assembled piecewise. -/
theorem Walk.combine {a f g z : α → α} {p q : ℝ} (h : Walk u l f z p)
    (j : Walk v l g z q) (dis : Disjoint u v)
    (af : ∀ i ∈ u, a i = f i) (ag : ∀ i ∈ v, a i = g i) :
    Walk (u ∪ v) l a z (p + q) := by
  induction h generalizing a g q with
  | nil hz =>
    cases j with
    | nil jz =>
      rw [add_zero]
      apply Walk.nil
      intro i hi
      rcases Finset.mem_union.mp hi with hu | hv
      · exact (af i hu).trans (hz i hu)
      · exact (ag i hv).trans (jz i hv)
  | @cons f d z t l p m hm mv mk tail ih =>
    cases j with
    | @cons _ e _ _ _ r n hn nv nk rest =>
      have md : Disjoint m n := dis.mono hm hn
      let c : α → α := fun i => if i ∈ u then d i else e i
      have cd : ∀ i ∈ u, c i = d i := fun i hi => if_pos hi
      have ce : ∀ i ∈ v, c i = e i := fun i hi =>
        if_neg (fun h => Finset.disjoint_left.mp dis h hi)
      have sub : m ∪ n ⊆ u ∪ v := Finset.union_subset_union hm hn
      rw [add_add_add_comm, ← Finset.sum_union md]
      apply Walk.cons (m ∪ n) sub _ _ (ih rest cd ce)
      · intro i hi
        rcases Finset.mem_union.mp hi with hu | hv
        · rw [cd i hu, af i hu]
          exact mv i hu
        · rw [ce i hv, ag i hv]
          exact nv i hv
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨i, hi, ei, di⟩ := mk x hx
          exact ⟨i, Finset.mem_union_left _ hi, (af i hi).trans ei, (cd i hi).trans di⟩
        · obtain ⟨i, hi, ei, di⟩ := nk x hx
          exact ⟨i, Finset.mem_union_right _ hi, (ag i hi).trans ei, (ce i hi).trans di⟩

theorem total_union (dis : Disjoint u v) (l : Tape α) :
    total (u ∪ v) l = total u l + total v l := by
  induction l with
  | nil => simp [total]
  | cons t l ih =>
    simp only [total, Finset.sum_union dis, ih]
    exact add_add_add_comm _ _ _ _

theorem Restores.union (h : Restores u l b) (j : Restores v l c) (dis : Disjoint u v) :
    Restores (u ∪ v) l (b+c) := by
  obtain ⟨p, wp, ep⟩ := h
  obtain ⟨q, wq, eq⟩ := j
  refine ⟨_, wp.combine (a := id) wq dis (fun _ _ => rfl) (fun _ _ => rfl), ?_⟩
  rw [total_union dis]
  linarith

theorem onSet_of_maps {p : Equiv.Perm α} (h : ∀ i ∈ u, p i ∈ u) : OnSet u p := by
  have eq : u.image p = u := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr h) (Finset.card_image_of_injective u p.injective).ge
  intro i
  conv => lhs; rw [← eq]
  exact p.injective.mem_finset_image

theorem Valid.restrict (h : Valid s l b) (sub : u ⊆ s)
    (keep : ∀ t ∈ l, OnSet u t.p) : Valid u l b := by
  intro t ht
  refine ⟨keep t ht, le_trans ?_ (h t ht).2⟩
  have pos (v : Finset α) : 0 ≤ ∑ i ∈ v, t.w i := by
    induction v using Finset.induction_on with
    | empty => simp
    | insert i v hi hv =>
      rw [Finset.sum_insert hi]
      exact add_nonneg (t.nonneg i) hv
  rw [← Finset.sum_sdiff sub]
  exact le_add_of_nonneg_left (pos _)

end Split

/-! ## Pairing complete intervals -/

def Reach : Tape α → α → α → Prop
  | [], x, y => x = y
  | t :: l, x, y => Reach l x y ∨ Reach l (t.p x) y

def Complete (s : Finset α) (l : Tape α) := ∀ x ∈ s, ∀ y ∈ s, Reach l x y

theorem reach_self (x : α) (l : Tape α) : Reach l x x := by
  induction l with
  | nil => exact rfl
  | cons _ _ ih => exact Or.inl ih

theorem reach_skip (l : Tape α) {x y : α} (h : Reach k x y) :
    Reach (l ++ k) x y := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact Or.inl ih

theorem bridge {a z : α → α} (h : ∀ i ∈ s, Reach l (a i) (z i)) :
    Walk s l a z 0 := by
  classical
  induction l generalizing a with
  | nil => exact .nil h
  | cons t l ih =>
    let d := fun i => if Reach l (a i) (z i) then a i else t.p (a i)
    have mv : ∀ i ∈ s, d i = a i ∨ d i = t.p (a i) := by
      intro i _
      unfold d
      split <;> simp
    have tail : Walk s l d z 0 := by
      apply ih
      intro i hi
      unfold d
      split
      · assumption
      · exact Or.resolve_left (h i hi) (by assumption)
    simpa using Walk.cons (t := t) (∅ : Finset α) (by simp) mv (by simp) tail

theorem OnSet.symm {p : Equiv.Perm α} (h : OnSet s p) : OnSet s p.symm := by
  intro i
  simpa using (h (p.symm i)).symm

theorem OnSet.trans {p q : Equiv.Perm α} (h : OnSet s p) (g : OnSet s q) :
    OnSet s (p.trans q) := fun i => (g (p i)).trans (h i)

/-- All prescribed transitions can be marked when starting at a permutation
of the current domain. The final permutation is the composite. -/
theorem retain (h : Valid s l b) :
    ∃ σ : Equiv.Perm α, OnSet s σ ∧ ∀ τ : Equiv.Perm α, OnSet s τ →
      Walk s l τ (σ ∘ τ) (total s l) := by
  induction l with
  | nil =>
    exact ⟨Equiv.refl α, fun _ => Iff.rfl, fun _ _ => .nil fun _ _ => rfl⟩
  | cons t l ih =>
    obtain ⟨⟨ht, _⟩, hl⟩ := Valid.cons.mp h
    obtain ⟨σ, hs, hw⟩ := ih hl
    refine ⟨t.p.trans σ, ht.trans hs, ?_⟩
    intro τ hτ
    refine Walk.cons s (Finset.Subset.refl _) (fun i _ => Or.inr rfl) ?_
      (hw (τ.trans t.p) (hτ.trans ht))
    intro x hx
    refine ⟨τ.symm x, (hτ.symm x).mpr hx, τ.apply_symm_apply x, ?_⟩
    exact congrArg t.p (τ.apply_symm_apply x)

/-- Keep every mark in the heavier interval. The other interval supplies
independent unmarked paths, before or after the retained permutation. -/
theorem pair (hl : Valid s l b) (hk : Valid s k b) (cl : Complete s l)
    (ck : Complete s k) : Restores s (l ++ k) 0 := by
  rcases le_total (total s k) (total s l) with h | h
  · obtain ⟨σ, hs, hw⟩ := retain hl
    have first : Walk s l id σ (total s l) := hw (Equiv.refl α) (fun _ => Iff.rfl)
    have last : Walk s k σ id 0 := bridge fun i hi => ck _ ((hs i).mpr hi) i hi
    refine ⟨_, first.append last, ?_⟩
    rw [total_append]
    linarith
  · obtain ⟨σ, hs, hw⟩ := retain hk
    have first : Walk s l id σ.symm 0 := bridge fun i hi => cl i hi _ ((hs.symm i).mpr hi)
    have last : Walk s k σ.symm id (total s k) := by
      have eq : σ ∘ σ.symm = id := funext σ.apply_symm_apply
      rw [← eq]
      exact hw σ.symm hs.symm
    refine ⟨_, first.append last, ?_⟩
    rw [total_append]
    linarith

/-- Cut at a first complete nonempty prefix. -/
def Full (s : Finset α) (l : Tape α) := l ≠ [] ∧ Complete s l

theorem firstFull (h : Full s l) :
    ∃ a t r, l = (a ++ [t]) ++ r ∧ ¬ Full s a ∧ Full s (a ++ [t]) := by
  suffices ∀ p k, ¬ Full s p → Full s (p ++ k) →
      ∃ a t r, p ++ k = (a ++ [t]) ++ r ∧ ¬ Full s a ∧ Full s (a ++ [t]) from
    this [] l (fun g => g.1 rfl) h
  intro p k
  induction k generalizing p with
  | nil =>
    simp only [List.append_nil]
    exact fun hp hk => False.elim (hp hk)
  | cons t k ih =>
    intro hp hk
    rw [show p ++ t :: k = (p ++ [t]) ++ k by simp] at hk ⊢
    by_cases g : Full s (p ++ [t])
    · exact ⟨p, t, k, rfl, hp, g⟩
    · exact ih _ g hk

/-! ## Incomplete intervals

It suffices to maintain a nonempty *subset* of the labels reachable from a
fixed start. At a step that fails to preserve the current subset, insert a
single new reachable label. Thus each step we discard increases its size by
exactly one. The arguments about marked paths use no choices from this search.
-/

def Keeps (u : Finset α) (l : Tape α) := ∀ t ∈ l, OnSet u t.p

theorem firstExit (h : ¬ Keeps u l) :
    ∃ a t r x, l = a ++ t :: r ∧ Keeps u a ∧ x ∈ u ∧ t.p x ∉ u := by
  classical
  induction l with
  | nil => exact False.elim (h (by simp [Keeps]))
  | cons t l ih =>
    by_cases g : ∀ i ∈ u, t.p i ∈ u
    · have ht := onSet_of_maps g
      have hl : ¬ Keeps u l := fun hh => h (by simpa [Keeps, ht] using hh)
      obtain ⟨a, v, r, x, e, ha, hx, nx⟩ := ih hl
      exact ⟨t :: a, v, r, x, by simp [e], by simpa [Keeps, ht] using ha, hx, nx⟩
    · have witness : ∃ x ∈ u, t.p x ∉ u := by
        by_contra hn
        exact g fun x hx => Classical.byContradiction fun nx => hn ⟨x, hx, nx⟩
      obtain ⟨x, hx, nx⟩ := witness
      exact ⟨[], t, l, x, rfl, by simp [Keeps], hx, nx⟩

def Smaller (s : Finset α) (b : ℝ) :=
  ∀ u : Finset α, u.card < s.card → ∀ l, Valid u l b →
    Restores u l (10 ^ u.card * b)

section Incomplete
variable [DecidableEq α]

theorem stable (ih : Smaller s b) (valid : Valid s l b) (sub : u ⊆ s)
    (ne : u.Nonempty) (lt : u.card < s.card) (keep : Keeps u l) :
    Restores s l ((10 ^ u.card + 10 ^ (s.card - u.card)) * b) := by
  have kc : Keeps (s \ u) l := by
    intro t ht i
    simp only [Finset.mem_sdiff, (valid t ht).1 i, keep t ht i]
  have g := ih u lt l (valid.restrict sub keep)
  have f := ih (s \ u) (Finset.card_lt_card (Finset.sdiff_ssubset sub ne))
    l (valid.restrict Finset.sdiff_subset kc)
  have join := f.union g Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset sub, Finset.card_sdiff sub, add_comm, ← add_mul] at join
  exact join

/-- Bound for the remaining error coefficient with a tracked labels out of q.
The drop in this potential pays for a stable run and one discarded step. -/
def budget (q a : ℕ) : ℝ :=
  (10 ^ q - 10 ^ a + 12 * 10 ^ (q - a)) / 6

theorem budget_end {q a : ℕ} (lt : a < q) :
    (10 : ℝ) ^ a + 10 ^ (q-a) ≤ budget q a := by
  have ha : (1:ℝ) ≤ 10 ^ a := one_le_pow₀ (by norm_num)
  have hd : (1:ℝ) ≤ 10 ^ (q-a) := one_le_pow₀ (by norm_num)
  have prod : (10:ℝ)^a * 10 ≤ 10^q := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) lt
  unfold budget
  linarith

theorem budget_step {q a : ℕ} (lt : a < q) :
    (10 : ℝ) ^ a + 10 ^ (q-a) + 1 + budget q (a+1) ≤ budget q a := by
  have ha : (1:ℝ) ≤ 10 ^ a := one_le_pow₀ (by norm_num)
  have hd : (1:ℝ) ≤ 10 ^ (q-(a+1)) := one_le_pow₀ (by norm_num)
  have eq : (10:ℝ)^(q-a) = 10^(q-(a+1))*10 := by
    rw [← pow_succ, show q - (a+1) + 1 = q-a by omega]
  unfold budget
  rw [eq, pow_succ]
  linarith

theorem budget_start {q : ℕ} (h : 1 ≤ q) :
    budget q 1 ≤ ((10:ℝ)^q - 1)/2 := by
  have hd : (1:ℝ) ≤ 10 ^ (q-1) := one_le_pow₀ (by norm_num)
  have eq : (10:ℝ)^q = 10^(q-1)*10 := by
    rw [← pow_succ, Nat.sub_add_cancel h]
  unfold budget
  rw [eq, pow_one]
  linarith

/-- No label of u can reach y through the remaining tape. This invariant
ensures that u is proper and that inserting a new reachable label is safe.
Recursion consumes the first stable run and the step immediately following it. -/
theorem blocked {l : Tape α} {u : Finset α} (ih : Smaller s b) (hb : 0 ≤ b) (valid : Valid s l b)
    (sub : u ⊆ s) (ne : u.Nonempty) {y : α} (hy : y ∈ s)
    (miss : ∀ x ∈ u, ¬ Reach l x y) :
    Restores s l (budget s.card u.card * b) := by
  have lt : u.card < s.card := Finset.card_lt_card
    ⟨sub, fun rev => miss y (rev hy) (reach_self y l)⟩
  by_cases keep : Keeps u l
  · exact (stable ih valid sub ne lt keep).mono
      (mul_le_mul_of_nonneg_right (budget_end lt) hb)
  obtain ⟨a, t, r, x, e, ka, hx, out⟩ := firstExit keep
  have cut : l = (a ++ [t]) ++ r := by simp [e]
  obtain ⟨f, hr⟩ := Valid.append.mp (cut ▸ valid : Valid s ((a ++ [t]) ++ r) b)
  obtain ⟨ha, ht⟩ := Valid.append.mp f
  have take := (stable ih ha sub ne lt ka).append (discard ht hb)
  have inS := ((ht t (by simp)).1 x).mpr (sub hx)
  have sub' : insert (t.p x) u ⊆ s := Finset.insert_subset inS sub
  have miss' : ∀ z ∈ insert (t.p x) u, ¬ Reach r z y := by
    intro z hz reach
    rw [e] at miss
    rcases Finset.mem_insert.mp hz with eq | hz
    · subst z
      exact miss x hx (reach_skip a (Or.inr reach))
    · exact miss z hz (reach_skip a (Or.inl reach))
  have more := blocked ih hb hr sub' (Finset.insert_nonempty _ _) hy miss'
  rw [Finset.card_insert_of_not_mem out] at more
  rw [cut]
  apply (take.append more).mono
  have le := mul_le_mul_of_nonneg_right (budget_step lt) hb
  simpa only [add_mul, one_mul] using le
termination_by l.length
decreasing_by rw [e, List.length_append, List.length_cons]; omega

end Incomplete

/-- An incomplete or empty tape costs at most the reserved half of the error,
with enough left for one discarded step between two such tapes. -/
theorem incomplete (ih : Smaller s b) (hb : 0 ≤ b) (valid : Valid s l b)
    (short : ¬ Full s l) : Restores s l (((10:ℝ)^s.card - 1)/2 * b) := by
  classical
  by_cases e : l = []
  · subst l
    apply (Restores.nil s).mono
    have hp : (1:ℝ) ≤ 10 ^ s.card := one_le_pow₀ (by norm_num)
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hp) (by norm_num)) hb
  have witness : ∃ x ∈ s, ∃ y ∈ s, ¬ Reach l x y := by
    apply Classical.byContradiction
    intro hn
    exact short ⟨e, fun x hx y hy => Classical.byContradiction fun f => hn ⟨x, hx, y, hy, f⟩⟩
  obtain ⟨x, hx, y, hy, miss⟩ := witness
  have g := blocked ih hb valid (Finset.singleton_subset_iff.mpr hx)
    (Finset.singleton_nonempty x) hy (by simpa using miss)
  rw [Finset.card_singleton] at g
  exact g.mono (mul_le_mul_of_nonneg_right
    (budget_start (Finset.card_pos.mpr ⟨x, hx⟩)) hb)

/-! ## Outer inductions -/

/-- Consume two complete prefixes at a time. A lone complete prefix is
cut immediately before its last step, leaving two short intervals. -/
theorem scan {l : Tape α} (ih : Smaller s b) (hb : 0 ≤ b) (valid : Valid s l b) :
    Restores s l (10 ^ s.card * b) := by
  by_cases full : Full s l
  · obtain ⟨a, t, r, e, short, ca⟩ := firstFull full
    obtain ⟨ha, hr⟩ := Valid.append.mp (e ▸ valid : Valid s ((a ++ [t]) ++ r) b)
    by_cases full' : Full s r
    · obtain ⟨d, v, k, er, _, cd⟩ := firstFull full'
      obtain ⟨hd, hk⟩ := Valid.append.mp (er ▸ hr : Valid s ((d ++ [v]) ++ k) b)
      have good := (pair ha hd ca.2 cd.2).append (scan ih hb hk)
      rw [zero_add, List.append_assoc (a ++ [t])] at good
      rw [e, er]
      exact good
    · obtain ⟨hp, ht⟩ := Valid.append.mp ha
      rw [e]
      apply (((incomplete ih hb hp short).append (discard ht hb)).append
        (incomplete ih hb hr full')).mono
      linarith
  · apply (incomplete ih hb valid full).mono
    apply mul_le_mul_of_nonneg_right _ hb
    have hp : (1:ℝ) ≤ 10 ^ s.card := one_le_pow₀ (by norm_num)
    linarith
termination_by l.length
decreasing_by rw [e, er]; simp only [List.length_append, List.length_singleton]; omega

/-- The restoration lemma for any finite invariant domain and any common bound b
on the total weight of a step. -/
theorem restore {s : Finset α} {l : Tape α} (hb : 0 ≤ b) (valid : Valid s l b) :
    Restores s l (10 ^ s.card * b) := by
  apply scan _ hb valid
  intro u lt k h
  exact restore hb h
termination_by s.card

/-- The actual maximum step weight, starting at zero to cover the empty tape. -/
def peak (s : Finset α) : Tape α → ℝ
  | [] => 0
  | t :: l => max (∑ i ∈ s, t.w i) (peak s l)

theorem peak_nonneg (s : Finset α) (l : Tape α) : 0 ≤ peak s l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih => exact ih.trans (le_max_right _ _)

theorem le_peak (s : Finset α) (h : t ∈ l) : (∑ i ∈ s, t.w i) ≤ peak s l := by
  induction l with
  | nil => simp at h
  | cons v l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The bound with all elements of an arbitrary finite type as labels. -/
theorem restoration_fintype [Fintype α] (l : Tape α) :
    ∃ r, Walk Finset.univ l id id r ∧
      total Finset.univ l / 2 - 10 ^ Fintype.card α * peak Finset.univ l ≤ r := by
  have h : Valid Finset.univ l (peak Finset.univ l) :=
    fun _ ht => ⟨fun _ => by simp, le_peak _ ht⟩
  exact restore (peak_nonneg _ _) h

/-- Section 8 for arbitrary permutations of q labels, including zero labels. -/
theorem restoration {q : ℕ} (l : Tape (Fin q)) :
    ∃ r, Walk Finset.univ l id id r ∧
      total Finset.univ l / 2 - 10 ^ q * peak Finset.univ l ≤ r := by
  simpa only [Fintype.card_fin] using restoration_fintype l

end
end Gap.Reset
