import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic


/-!
# Sampling and windows (Sections 4 and 5)

Customer probabilities, lengths and outcome weights are real. The sampling
estimate is proved both for a general one-set tail bound and directly
from coordinate independence. Lists represent finite collections.
The cost estimate proves the required shortcutting by path induction.
-/

noncomputable section
namespace Gap.Windows

variable {V J Ω : Type}

def mass (p : V → ℝ) : List V → ℝ
  | [] => 0
  | x :: xs => p x + mass p xs

theorem mass_append (p : V → ℝ) (xs ys : List V) :
    mass p (xs ++ ys) = mass p xs + mass p ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [List.cons_append, mass, ih, add_assoc]

theorem mass_cap {p : V → ℝ} {a : ℝ} {xs : List V}
    (h : ∀ x ∈ xs, p x ≤ a) : mass p xs ≤ xs.length * a := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (by simp [hy]))
    simp only [mass, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem mass_erase [DecidableEq V] (p : V → ℝ) (x : V) {ys : List V}
    (hx : x ∈ ys) : mass p ys = p x + mass p (ys.erase x) := by
  induction ys with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : y = x
    · subst y; simp [mass]
    · have hn : x ≠ y := Ne.symm h
      have hxy : x ∈ ys := by simpa [hn] using hx
      rw [List.erase_cons_tail (by simp [h]), mass, mass, ih hxy]
      rw [add_left_comm]

/-- A duplicate-free union has mass at most that of any list covering it.
The cover may contain duplicates. -/
theorem mass_mono {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) {xs ys : List V}
    (hd : xs.Nodup) (h : xs ⊆ ys) : mass p xs ≤ mass p ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    simp only [mass]
    clear h
    induction ys with
    | nil => simp [mass]
    | cons y ys ih => exact add_nonneg (hp y) ih
  | cons x xs ih =>
    obtain ⟨hn, hd'⟩ := List.nodup_cons.mp hd
    have he := mass_erase p x (h (by simp : x ∈ x :: xs))
    rw [mass, he]
    apply add_le_add_left
    apply ih hd'
    intro v hv
    have hne : v ≠ x := fun heq => hn (heq ▸ hv)
    exact (List.mem_erase_of_ne hne).mpr (h (by simp [hv]))

/-- A successful schedule lists its groups in the original window order. -/
structure Schedule (C : J → V → Bool) (ok : List V → Prop)
    (wins : List J) (free : List V) (groups : List (J × List V)) : Prop where
  ordered : (groups.map Prod.fst).Sublist wins
  valid : ∀ a ∈ groups, ok a.2 ∧ ∀ v ∈ a.2, C a.1 v
  available : groups.flatMap Prod.snd ⊆ free
  distinct : (groups.flatMap Prod.snd).Nodup

/-- Record a cover of the failed windows in addition to the assignments.
Its extra part `spare` lists the candidates still available at each failure. -/
private theorem greedy (C : J → V → Bool) (p : V → ℝ) (s : ℝ) (ok : List V → Prop)
    (select : ∀ xs, s ≤ mass p xs → ∃ ys, ys.Sublist xs ∧ ok ys)
    (wins : List J) (free : List V) (hd : free.Nodup) :
    ∃ (groups : List (J × List V)) (bad : List J) (spare : List V),
      Schedule C ok wins free groups ∧
      bad.Sublist wins ∧ groups.length + bad.length = wins.length ∧
      mass p spare ≤ bad.length * s ∧
      ∀ i ∈ bad, ∀ v ∈ free, C i v → v ∈ groups.flatMap Prod.snd ++ spare := by
  classical
  induction wins generalizing free with
  | nil =>
    refine ⟨[], [], [], ?_, by simp, rfl, by simp [mass], by simp⟩
    constructor <;> simp
  | cons j wins ih =>
    by_cases h : s ≤ mass p (free.filter (C j))
    · obtain ⟨ys, hy, hok⟩ := select _ h
      have hyf : ys.Sublist free := hy.trans List.filter_sublist
      let rest := free.filter (fun v => decide (v ∉ ys))
      have hr : rest.Sublist free := List.filter_sublist
      obtain ⟨gs, bs, rs, hgs, hbs, hlen, hmass, hcov⟩ := ih rest (hd.sublist hr)
      refine ⟨(j, ys) :: gs, bs, rs, ?_, hbs.cons j, ?_, hmass, ?_⟩
      · constructor
        · exact hgs.ordered.cons₂ j
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨hok, fun v hv => (List.mem_filter.mp (hy.subset hv)).2⟩
          · exact hgs.valid a ha
        · intro v hv
          rw [List.flatMap_cons] at hv
          exact (List.mem_append.mp hv).elim (fun h' => hyf.subset h')
            (fun h' => hr.subset (hgs.available h'))
        · rw [List.flatMap_cons]
          apply List.pairwise_append.mpr
          refine ⟨hd.sublist hyf, hgs.distinct, ?_⟩
          intro x hx y hyy eq
          have hn : y ∉ ys := of_decide_eq_true (List.mem_filter.mp (hgs.available hyy)).2
          exact hn (eq ▸ hx)
      · simp only [List.length_cons]; omega
      · intro i hi v hv hc
        rw [List.flatMap_cons, List.append_assoc, List.mem_append]
        by_cases h' : v ∈ ys
        · exact Or.inl h'
        · exact Or.inr (hcov i hi v (List.mem_filter.mpr ⟨hv, decide_eq_true h'⟩) hc)
    · obtain ⟨gs, bs, rs, hgs, hbs, hlen, hmass, hcov⟩ := ih free hd
      refine ⟨gs, j :: bs, free.filter (C j) ++ rs,
        ⟨hgs.ordered.cons j, hgs.valid, hgs.available, hgs.distinct⟩,
        hbs.cons₂ j, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · rw [mass_append, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
      · intro i hi v hv hc
        rcases List.mem_cons.mp hi with rfl | hi
        · exact List.mem_append.mpr (.inr (List.mem_append.mpr
            (.inl (List.mem_filter.mpr ⟨hv, hc⟩))))
        · have hv' := hcov i hi v hv hc
          simp only [List.mem_append] at hv' ⊢
          exact hv'.imp_right Or.inr

/-- Expansion of every nonempty subcollection by a factor of four.
A list covering the union suffices in the conclusion. -/
def Expands (C : J → V → Bool) (p : V → ℝ) (s : ℝ)
    (wins : List J) (free : List V) : Prop :=
  ∀ bad : List J, bad.Sublist wins → 0 < bad.length →
    ∀ cover : List V, (∀ i ∈ bad, ∀ v ∈ free, C i v → v ∈ cover) →
       4 * (bad.length * s) < mass p cover

private theorem mass_groups {p : V → ℝ} {gs : List (J × List V)} {a : ℝ}
    (h : ∀ x ∈ gs, mass p x.2 ≤ a) :
    mass p (gs.flatMap Prod.snd) ≤ gs.length * a := by
  induction gs with
  | nil => simp [mass]
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (by simp [hy]))
    rw [List.flatMap_cons, mass_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem assignments {C : J → V → Bool} {p : V → ℝ} {s : ℝ} {wins : List J}
    {free : List V} (hd : free.Nodup) (hs : 0 ≤ s) (he : Expands C p s wins free)
    (ok : List V → Prop)
    (select : ∀ xs, s ≤ mass p xs → ∃ ys, ys.Sublist xs ∧ ok ys)
    (upper : ∀ xs, ok xs → mass p xs ≤ 2 * s) :
    ∃ gs, Schedule C ok wins free gs ∧ wins.length ≤ 2 * gs.length := by
  obtain ⟨gs, bs, rs, hgs, hbs, hlen, hmass, hcov⟩ := greedy C p s ok select wins free hd
  refine ⟨gs, hgs, ?_⟩
  apply Classical.byContradiction; intro h
  have hbg : gs.length ≤ bs.length := by omega
  have h₁ := he bs hbs (by omega) _ hcov
  rw [mass_append] at h₁
  have h₂ := mass_groups (p := p) (gs := gs) (a := 2*s)
    (fun x hx => upper x.2 (hgs.valid x hx).1)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbg) hs
  linarith [mul_nonneg (Nat.cast_nonneg bs.length) hs]

private theorem flat_length (hits : J → List V) (wins : List J) (g : Nat)
    (h : ∀ i ∈ wins, (hits i).length = g) :
    (wins.flatMap hits).length = wins.length * g := by
  induction wins with
  | nil => simp
  | cons i wins ih =>
    have hr := ih (fun j hj => h j (by simp [hj]))
    rw [List.flatMap_cons, List.length_append, hr, h i (by simp), List.length_cons,
      Nat.succ_mul, Nat.add_comm]

/-- The easy windows case with `a = 1/k` in probability units.
The bound counts distinct customers, not appearances. -/
theorem easy_assignments {C : J → V → Bool} {p : V → ℝ} {a : ℝ} {g : Nat} {wins : List J}
    {free : List V} (hd : free.Nodup) (ha : 0 < a) (hp : ∀ v, p v ≤ a)
    (he : Expands C p (g * a) wins free) :
    ∃ gs, Schedule C (fun ys => ys.length = g) wins free gs ∧
      wins.length * g ≤ 2 * (gs.flatMap Prod.snd).length := by
  have select : ∀ xs, g * a ≤ mass p xs → ∃ ys : List V, ys.Sublist xs ∧ ys.length = g := by
    intro xs h
    have hl : g ≤ xs.length := Nat.cast_le.mp (le_of_mul_le_mul_right
      (le_trans h (mass_cap (fun v _ => hp v))) ha)
    exact ⟨xs.take g, List.take_sublist g xs, by rw [List.length_take, Nat.min_eq_left hl]⟩
  have hu : ∀ xs : List V, xs.length = g → mass p xs ≤ 2 * (g * a) := by
    intro xs h
    have hh := mass_cap (xs := xs) (fun v _ => hp v)
    rw [h] at hh
    have hn : 0 ≤ (g : ℝ) * a := by positivity
    linarith
  obtain ⟨gs, hg, h⟩ := assignments hd (by positivity) he _ select hu
  refine ⟨gs, hg, ?_⟩
  rw [flat_length Prod.snd gs g (fun i hi => (hg.valid i hi).1), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right g h

private theorem select_light {p : V → ℝ} {s : ℝ} (hs : 0 ≤ s) (hp : ∀ v, p v ≤ s)
    (xs : List V) (h : s ≤ mass p xs) :
    ∃ ys, ys.Sublist xs ∧ s ≤ mass p ys ∧ mass p ys ≤ 2 * s := by
  induction xs with
  | nil => exact ⟨[], by simp, h, by simp only [mass]; linarith⟩
  | cons x xs ih =>
    by_cases ht : s ≤ mass p xs
    · obtain ⟨ys, hl, hh⟩ := ih ht
      exact ⟨ys, hl.cons x, hh⟩
    · refine ⟨x :: xs, by simp, h, ?_⟩
      rw [mass]
      have := hp x
      linarith

/-- Weighted light-remainder case. A failed group consumes no customers. -/
theorem light_assignments {C : J → V → Bool} {p : V → ℝ} {s : ℝ} {wins : List J}
    {free : List V} (hd : free.Nodup) (hs : 0 ≤ s) (hp : ∀ v, p v ≤ s)
    (he : Expands C p s wins free) :
    ∃ gs, Schedule C (fun ys => s ≤ mass p ys ∧ mass p ys ≤ 2 * s) wins free gs ∧
      wins.length * s ≤ 2 * mass p (gs.flatMap Prod.snd) := by
  obtain ⟨gs, hg, h⟩ := assignments hd hs he _ (select_light hs hp) (fun _ hx => hx.2)
  refine ⟨gs, hg, ?_⟩
  have hl : ∀ i ∈ gs, s ≤ mass p i.2 := fun i hi => (hg.valid i hi).1.1
  have hl' : gs.length * s ≤ mass p (gs.flatMap Prod.snd) := by
    clear h hg
    induction gs with
    | nil => simp [mass]
    | cons x xs ih =>
      have hra := ih (fun y hy => hl y (by simp [hy]))
      have hrb := hl x (by simp)
      rw [List.flatMap_cons, mass_append, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have h' : (wins.length : ℝ) ≤ 2 * gs.length := by exact_mod_cast h
  have h'' := mul_le_mul_of_nonneg_right h' hs
  linarith

section Sampling

def unionOf (free : List V) (C : J → V → Bool) (js : List J) :=
  free.filter (fun v => js.any (fun i => C i v))

def hitsIn (X : V → Bool) (xs : List V) := (xs.filter X).length

/-- The simultaneous event at C₁ = 4. A family label may be repeated. -/
def Simultaneous (free : List V) (C : J → V → Bool) (family : List J)
    (p : V → ℝ) (s : ℝ) (X : V → Bool) : Prop :=
  ∀ js : List J, js ⊆ family → 0 < js.length →
    100 * js.length ≤ hitsIn X (unionOf free C js) →
    4 * (js.length * s) < mass p (unionOf free C js)

private theorem sub_flat {xs ys : List J} (f : J → List V) (h : xs.Sublist ys) :
    (xs.flatMap f).Sublist (ys.flatMap f) := by
  induction h with
  | slnil => simp
  | @cons l₁ l₂ i h ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | @cons₂ l₁ l₂ i h ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.Sublist.append (by simp) ih

private theorem length_mono {xs ys : List V} (hd : xs.Nodup) (h : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  have h₁ : ∀ zs : List V, mass (fun _ => 1) zs = zs.length := by
    intro zs
    induction zs with
    | nil => simp [mass]
    | cons x xs ih => rw [mass, ih, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
  have hm := mass_mono (p := fun _ => 1) (fun _ => zero_le_one) hd h
  rw [h₁, h₁] at hm
  exact Nat.cast_le.mp hm

/-- Uniform event ⇒ expansion for *any* later choice of windows with 100
disjoint sampled witnesses each. The witness lists need not be predetermined. -/
theorem expansion_of_sample {free : List V} {C : J → V → Bool} {family wins : List J}
    {p : V → ℝ} {s : ℝ} {X : V → Bool}
    (hd : free.Nodup) (hp : ∀ v, 0 ≤ p v) (hs : Simultaneous free C family p s X)
    (hw : wins ⊆ family) (points : J → List V)
    (hdp : (wins.flatMap points).Nodup)
    (hlen : ∀ i ∈ wins, (points i).length = 100)
    (hvalid : ∀ i ∈ wins, ∀ v ∈ points i, v ∈ free ∧ X v ∧ C i v) :
    Expands C p s wins free := by
  intro bad hb hne cover hcov
  have hc : unionOf free C bad ⊆ cover := by
    intro v hv
    obtain ⟨hvf, ht⟩ := List.mem_filter.mp hv
    obtain ⟨i, hi, hi'⟩ := List.any_eq_true.mp ht
    exact hcov i hi v hvf hi'
  have hh : bad.flatMap points ⊆ (unionOf free C bad).filter X := by
    intro v hv
    obtain ⟨i, hi, hi'⟩ := List.mem_flatMap.mp hv
    obtain ⟨hvf, hx, hc'⟩ := hvalid i (hb.subset hi) v hi'
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨hvf, List.any_eq_true.mpr ⟨i, hi, hc'⟩⟩, hx⟩
  have hh' := length_mono (hdp.sublist (sub_flat points hb)) hh
  rw [flat_length points bad 100 (fun i hi => hlen i (hb.subset hi)), Nat.mul_comm] at hh'
  have h₁ := hs bad (List.Subset.trans hb.subset hw) hne hh'
  exact lt_of_lt_of_le h₁ (mass_mono hp (hd.sublist List.filter_sublist) hc)

/-- Normalized positive expectation. In particular this includes finite
weighted sample spaces. Measurability is unnecessary on a finite space. -/
structure Expectation (Ω : Type) where
  E : (Ω → ℝ) → ℝ
  const : ∀ x, E (fun _ => x) = x
  add : ∀ f g, E (fun w => f w + g w) = E f + E g
  scale : ∀ (x : ℝ) f, E (fun w => x * f w) = x * E f
  mono : ∀ {f g}, (∀ w, f w ≤ g w) → E f ≤ E g

open Classical in
def indicator (A : Ω → Prop) (w : Ω) : ℝ := if A w then 1 else 0

def Expectation.prob (e : Expectation Ω) (P : Ω → Prop) := e.E (indicator P)

variable (e : Expectation Ω)

theorem prob_mono {P Q : Ω → Prop} (h : ∀ w, P w → Q w) : e.prob P ≤ e.prob Q := by
  apply e.mono
  intro w
  by_cases hp : P w
  · simp [indicator, hp, h w hp]
  · by_cases hq : Q w <;> simp [indicator, hp, hq]

private theorem prob_empty {P : Ω → Prop} (h : ∀ w, ¬ P w) : e.prob P = 0 := by
  unfold Expectation.prob
  have he : indicator P = fun _ => 0 := funext (fun w => by simp [indicator, h w])
  rw [he, e.const]

private theorem prob_split {P Q R : Ω → Prop} (h : ∀ w, P w → Q w ∨ R w) :
    e.prob P ≤ e.prob Q + e.prob R := by
  unfold Expectation.prob
  rw [← e.add]
  apply e.mono
  intro w
  by_cases hp : P w
  · rcases h w hp with hq | hr
    · by_cases hr : R w <;> simp [indicator, hp, hq, hr]
    · by_cases hq : Q w <;> simp [indicator, hp, hq, hr]
  · by_cases hq : Q w <;> by_cases hr : R w <;> simp [indicator, hp, hq, hr]

private theorem union_bound (P : J → Ω → Prop) (xs : List J) (a : ℝ)
    (h : ∀ x ∈ xs, e.prob (P x) ≤ a) :
    e.prob (fun w => ∃ x ∈ xs, P x w) ≤ xs.length * a := by
  induction xs with
  | nil => simp only [List.length_nil, Nat.cast_zero, zero_mul]; exact le_of_eq (prob_empty e (by simp))
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hh := h x (by simp)
    refine le_trans (prob_split e (Q := P x) (R := fun w => ∃ y ∈ xs, P y w) ?_) ?_
    · rintro w ⟨y, hy, hp⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl hp
      · exact Or.inr ⟨y, hy, hp⟩
    · rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- Count ordered choices, including repetitions. -/
private theorem tuples (f : List J) (r : ℕ) (P : List J → Ω → Prop) (b : ℝ)
    (h : ∀ js : List J, js ⊆ f → js.length = r → e.prob (P js) ≤ b) :
    e.prob (fun w => ∃ js : List J, js ⊆ f ∧ js.length = r ∧ P js w) ≤
      (f.length : ℝ)^r * b := by
  induction r generalizing P with
  | zero =>
    rw [pow_zero, one_mul]
    refine le_trans (prob_mono e (Q := P []) ?_) (h [] (by simp) rfl)
    rintro w ⟨js, _, hlen, hp⟩
    have he : js = [] := by simpa using hlen
    simpa [he] using hp
  | succ r ih =>
    let Q : J → Ω → Prop := fun x w =>
      ∃ js : List J, js ⊆ f ∧ js.length = r ∧ P (x :: js) w
    have hm : ∀ x ∈ f, e.prob (Q x) ≤ (f.length : ℝ)^r * b := by
      intro x hx
      apply ih (fun js => P (x :: js))
      intro js hj hl
      exact h (x :: js) (List.cons_subset.mpr ⟨hx,hj⟩) (by simp [hl])
    rw [pow_succ', mul_assoc]
    refine le_trans (prob_mono e ?_) (union_bound e Q f _ hm)
    rintro w ⟨js, hj, hl, hp⟩
    cases js with
    | nil => simp at hl
    | cons i js =>
      obtain ⟨hi,hj'⟩ := List.cons_subset.mp hj
      exact ⟨i, hi, js, hj', by simpa using hl, hp⟩

private theorem geom_bound (P : ℕ → Ω → Prop) (t : ℝ) (ht : 0 ≤ t)
    (ht' : 2*t ≤ 1) (h : ∀ r, 0 < r → e.prob (P r) ≤ t^r)
    (z n : ℕ) (hz : 0 < z) :
    e.prob (fun w => ∃ r, z ≤ r ∧ r < z+n ∧ P r w) ≤ 2 * t^z := by
  induction n generalizing z with
  | zero =>
    rw [prob_empty e (by rintro w ⟨r, hr, hr', _⟩; omega)]
    positivity
  | succ n ih =>
    have h₁ := ih (z+1) (by omega)
    have h₂ := h z hz
    have h₃ := mul_le_mul_of_nonneg_right ht' (pow_nonneg ht z)
    rw [pow_succ] at h₁
    refine le_trans (prob_split e (Q := P z)
      (R := fun w => ∃ r, z+1 ≤ r ∧ r < z+1+n ∧ P r w) ?_) ?_
    · rintro w ⟨r, hr, hr', hp⟩
      by_cases he : r = z
      · subst r; exact Or.inl hp
      · exact Or.inr ⟨r, by omega, by omega, hp⟩
    · linarith

/-- Simultaneous sampling, quantitative form. Substitute
`q = (e C₁ ρ / 100)^100` and `s = C₁ ρ / 4`. Only a one-set tail
estimate is assumed. The conclusion applies to unbounded union sizes. -/
theorem simultaneous_bound (free : List V) (C : J → V → Bool) (family : List J)
    (p : V → ℝ) (s : ℝ) (X : Ω → V → Bool) (q : ℝ)
    (hq : 0 ≤ q) (hsmall : 2 * (family.length * q) ≤ 1)
    (tail : ∀ (U : List V), U.Sublist free → ∀ r : ℕ, 0 < r →
      mass p U ≤ 4 * (r * s) →
      e.prob (fun w => 100 * r ≤ hitsIn (X w) U) ≤ q^r) :
    e.prob (fun w => ¬ Simultaneous free C family p s (X w)) ≤
      2 * (family.length * q) := by
  let violation := fun (js : List J) (w : Ω) =>
    100 * js.length ≤ hitsIn (X w) (unionOf free C js) ∧
    mass p (unionOf free C js) ≤ 4 * (js.length * s)
  let P := fun (r : ℕ) (w : Ω) =>
    ∃ js : List J, js ⊆ family ∧ js.length = r ∧ violation js w
  have h : ∀ r, 0 < r → e.prob (P r) ≤ (family.length * q)^r := by
    intro r hr
    rw [mul_pow]
    apply tuples e family r violation
    intro js _ hl
    by_cases hm : mass p (unionOf free C js) ≤ 4 * (r * s)
    · refine le_trans (prob_mono e ?_) (tail _ List.filter_sublist r hr hm)
      intro w hv
      rw [← hl]
      exact hv.1
    · rw [prob_empty e (by intro w hv; apply hm; rw [← hl]; exact hv.2)]
      positivity
  have hh := geom_bound e P _ (by positivity) hsmall h 1 free.length (by decide)
  rw [pow_one] at hh
  refine le_trans (prob_mono e ?_) hh
  intro w hw
  apply Classical.byContradiction
  intro hn
  apply hw
  intro js hj hr hhits
  have hu : hitsIn (X w) (unionOf free C js) ≤ free.length :=
    Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
  by_contra hm
  exact hn ⟨js.length, hr, by omega, js, hj, rfl, hhits, le_of_not_gt hm⟩

end Sampling

section Service

/-- Sum over unordered pairs of positions. -/
def pairs (p : V → ℝ) : List V → ℝ
  | [] => 0
  | v :: vs => p v * mass p vs + pairs p vs

theorem pairs_bound (p : V → ℝ) (xs : List V) : pairs p xs ≤ mass p xs ^ 2 / 2 := by
  induction xs with
  | nil => simp [mass, pairs]
  | cons v vs ih =>
    rw [pairs, mass]
    linarith [sq_nonneg (p v)]

theorem mass_nonneg {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (xs : List V) : 0 ≤ mass p xs := by
  induction xs with
  | nil => exact le_rfl
  | cons v vs ih => exact add_nonneg (hp v) ih

private theorem pairs_nonneg {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (xs : List V) :
    0 ≤ pairs p xs := by
  induction xs with
  | nil => exact le_rfl
  | cons v vs ih => exact add_nonneg (mul_nonneg (hp v) (mass_nonneg hp _)) ih

/-- Only pairwise independence is needed for the service estimate. -/
def bit (A : Ω → V → Bool) (w : Ω) (v : V) : ℝ := if A w v then 1 else 0

structure Service (e : Expectation Ω) (A : Ω → V → Bool) (p : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  single : ∀ v, e.E (fun w => bit A w v) = p v
  pair : ∀ u v, u ≠ v → e.E (fun w => bit A w u * bit A w v) = p u * p v

variable {e : Expectation Ω} {A : Ω → V → Bool} {p : V → ℝ}

theorem expected_count (h : Service e A p) (xs : List V) :
    e.E (fun w => mass (bit A w) xs) = mass p xs := by
  induction xs with
  | nil => exact e.const 0
  | cons v vs ih => simp only [mass, e.add, h.single, ih]

private theorem expected_cross (h : Service e A p) (u : V) (xs : List V) (hu : u ∉ xs) :
    e.E (fun w => bit A w u * mass (bit A w) xs) = p u * mass p xs := by
  induction xs with
  | nil => simp [mass, e.const]
  | cons v vs ih =>
    obtain ⟨hne,hu'⟩ : u ≠ v ∧ u ∉ vs := by simpa using hu
    simp only [mass, mul_add, e.add, h.pair u v hne, ih hu']

theorem expected_pairs (h : Service e A p) (xs : List V) (hd : xs.Nodup) :
    e.E (fun w => pairs (bit A w) xs) = pairs p xs := by
  induction xs with
  | nil => exact e.const 0
  | cons v vs ih =>
    obtain ⟨hn, hd'⟩ := List.nodup_cons.mp hd
    simp only [pairs, e.add, expected_cross h v vs hn, ih hd']

theorem active_count (A : Ω → V → Bool) (w : Ω) (xs : List V) :
    mass (bit A w) xs = ((xs.filter (A w)).length : ℝ) := by
  induction xs with
  | nil => simp [mass]
  | cons v vs ih =>
    rw [mass, ih]
    cases hv : A w v <;> simp [List.filter_cons, bit, hv, add_comm]

/-- Pointwise bound (t-1)₊ ≤ choose(t,2), with no independence assumption. -/
theorem active_pairs (A : Ω → V → Bool) (w : Ω) (xs : List V) :
    mass (bit A w) xs ≤ 1 + pairs (bit A w) xs := by
  induction xs with
  | nil => simp [mass, pairs]
  | cons v vs ih =>
    rw [mass, pairs]
    by_cases hv : A w v = true
    · have hh : bit A w v = 1 := by simp [bit, hv]
      rw [hh]
      have hn : ∀ u, 0 ≤ bit A w u := by intro u; unfold bit; split <;> simp
      linarith [pairs_nonneg hn vs]
    · have hh : bit A w v = 0 := by simp [bit, hv]
      simpa [hh] using ih

/-- Length from x through the internal vertices to y. -/
def path (d : V → V → ℝ) (x : V) : List V → V → ℝ
  | [], y => d x y
  | v :: vs, y => d x v + path d v vs y

structure Directed (d : V → V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  triangle : ∀ x y z, d x z ≤ d x y + d y z

variable {d : V → V → ℝ}

private theorem internal_path {y : V} {t D : ℝ} (u : V) (us : List V)
    (he : ∀ v ∈ u :: us, d v y ≤ t)
    (hi : ∀ v ∈ u :: us, ∀ w ∈ u :: us, d v w ≤ D) :
    path d u us y ≤ D * us.length + t := by
  induction us generalizing u with
  | nil => simpa [path] using he u (by simp)
  | cons v vs ih =>
    have hh := ih v (fun z hz => he z (List.mem_cons_of_mem _ hz))
      (fun z hz z' hz' => hi z (List.mem_cons_of_mem _ hz) z' (List.mem_cons_of_mem _ hz'))
    have h₁ := hi u (by simp) v (by simp)
    rw [path, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- The local estimate permits either a fixed endpoint allowance or an
allowance proportional to the probability of using this window. -/
theorem expected_window (h : Service e A p) {x y : V} {t D b a : ℝ}
    {xs : List V} (hd : xs.Nodup) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hb : d x y ≤ b) (ht : 2 * t ≤ b + a)
    (hx : ∀ v ∈ xs, d x v ≤ t) (hy : ∀ v ∈ xs, d v y ≤ t)
    (hi : ∀ v ∈ xs, ∀ u ∈ xs, d v u ≤ D) :
    e.E (fun w => path d x (xs.filter (A w)) y) ≤
      b + a * mass p xs + D * (mass p xs ^ 2 / 2) := by
  have h₁ : ∀ w, path d x (xs.filter (A w)) y ≤ b + a * mass (bit A w) xs +
      D * pairs (bit A w) xs := by
    intro w
    have hn : ∀ u, 0 ≤ bit A w u := by intro u; unfold bit; split <;> simp
    have hh := active_pairs A w xs
    have hm : xs.filter (A w) ⊆ xs := List.filter_sublist.subset
    rw [active_count] at hh ⊢
    cases he : xs.filter (A w) with
    | nil =>
      rw [path, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
      exact le_trans hb (le_add_of_nonneg_right (mul_nonneg hD (pairs_nonneg hn xs)))
    | cons u us =>
      rw [he] at hh hm
      have h₂ := internal_path (d := d) (y := y) (D := D) u us
        (fun z hz => hy z (hm hz)) (fun z hz z' hz' => hi z (hm hz) z' (hm hz'))
      have h₃ := hx u (hm (by simp))
      rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hh
      rw [path, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h₄ := mul_le_mul_of_nonneg_left (show (us.length : ℝ) ≤ pairs (bit A w) xs by
        linarith) hD
      have h₅ : 0 ≤ a * (us.length : ℝ) := by positivity
      linarith
  have h₂ := e.mono h₁
  rw [e.add, e.add, e.const, e.scale, e.scale, expected_count h, expected_pairs h xs hd] at h₂
  exact le_trans h₂ (add_le_add_left (mul_le_mul_of_nonneg_left (pairs_bound p xs) hD) _)

/-- Shortcut a vertex immediately after the current one. -/
private theorem skip (hd : Directed d) (x v : V) (vs : List V) (z : V) :
    path d x vs z ≤ d x v + path d v vs z := by
  cases vs with
  | nil => exact hd.triangle x v z
  | cons u us =>
    simp only [path]
    linarith [hd.triangle x v u]

theorem shortcut (hd : Directed d) {xs ys : List V} (h : xs.Sublist ys) (x z : V) :
    path d x xs z ≤ path d x ys z := by
  induction h generalizing x with
  | slnil => exact le_rfl
  | @cons l₁ l₂ i h ih => exact le_trans (ih x) (skip hd x i _ z)
  | @cons₂ l₁ l₂ i h ih => exact add_le_add_left (ih i) _

private theorem path_join (d : V → V → ℝ) (x y z : V) (xs ys : List V) :
    path d x (xs ++ y :: ys) z = path d x xs y + path d y ys z := by
  induction xs generalizing x with
  | nil => rfl
  | cons u us ih => rw [List.cons_append, path, path, ih, add_assoc]

/-- Length using the actual internal subpath length of each selected
window, shortcutting between windows. -/
def reference (d : V → V → ℝ) (x y : J → V) (len : J → ℝ) (o : V) :
    List J → V → ℝ
  | [], z => d o z
  | j :: js, z => d o (x j) + len j + reference d x y len (y j) js z

variable {x y : J → V} {len : J → ℝ}

private theorem skip_ref (hd : Directed d) (o v : V) (js : List J) (z : V) :
    reference d x y len o js z ≤ d o v + reference d x y len v js z := by
  cases js with
  | nil => exact hd.triangle o v z
  | cons i js =>
    simp only [reference]
    linarith [hd.triangle o v (x i)]

theorem restrict_ref (hd : Directed d) {js ks : List J} (h : js.Sublist ks)
    (hl : ∀ j ∈ ks, d (x j) (y j) ≤ len j) (o z : V) :
    reference d x y len o js z ≤ reference d x y len o ks z := by
  induction h generalizing o with
  | slnil => exact le_rfl
  | @cons l₁ l₂ i h ih =>
    have hi := hl i (by simp)
    have ht := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) o
    have hs := skip_ref (x := x) (y := y) (len := len) hd o (y i) l₂ z
    rw [reference]
    linarith [hd.triangle o (x i) (y i)]
  | @cons₂ l₁ l₂ i h ih =>
    exact add_le_add_left (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (y i)) _

/-- Concatenate the active members of a *fixed* schedule in order. This
theorem derives the shortcut inequality, allowing repeated dummy visits. -/
theorem expected_schedule (hd : Directed d) (e : Expectation Ω)
    (A : Ω → V → Bool) (o z : V) (gs : List (J × List V))
    {factor c : ℝ} (hf : 1 ≤ factor)
    (localCost : ∀ i ∈ gs, e.E (fun w => path d (x i.1) (i.2.filter (A w)) (y i.1))
      ≤ factor * len i.1 + c) :
    e.E (fun w => path d o ((gs.flatMap Prod.snd).filter (A w)) z) ≤
      factor * reference d x y len o (gs.map Prod.fst) z + gs.length * c := by
  induction gs generalizing o with
  | nil =>
    simp only [List.flatMap_nil, List.filter_nil, path, e.const, List.map_nil,
      reference, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    simpa using mul_le_mul_of_nonneg_right hf (hd.nonneg o z)
  | cons g gs ih =>
    have ht := ih (y g.1) (fun i hi => localCost i (List.mem_cons_of_mem _ hi))
    have hh := localCost g (by simp)
    have hstep : ∀ w, path d o (((g :: gs).flatMap Prod.snd).filter (A w)) z ≤
        d o (x g.1) + (path d (x g.1) (g.2.filter (A w)) (y g.1) +
          path d (y g.1) ((gs.flatMap Prod.snd).filter (A w)) z) := by
      intro w
      rw [List.flatMap_cons, List.filter_append, ← path_join]
      apply le_trans (skip hd o (x g.1) _ z)
      exact add_le_add_left (shortcut hd (List.Sublist.append (by simp)
        (List.Sublist.cons _ (by simp))) _ _) _
    have he := e.mono hstep
    rw [e.add, e.const, e.add] at he
    rw [List.map_cons, reference, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right hf (hd.nonneg o (x g.1))]

private theorem group_nodup {gs : List (J × List V)} {i : J × List V}
    (hd : (gs.flatMap Prod.snd).Nodup) (hi : i ∈ gs) : i.2.Nodup := by
  have hsub : [i].Sublist gs := List.singleton_sublist.mpr hi
  simpa using hd.sublist (sub_flat Prod.snd hsub)

/-- Pass from local bounds to the original reference tour, including all
unused windows. The lower bound on the batch size is supplied separately. -/
theorem batch_cost {C : J → V → Bool} {ok : List V → Prop} {wins : List J}
    {free : List V} {gs : List (J × List V)} (sched : Schedule C ok wins free gs)
    (hd : Directed d) (e : Expectation Ω) (A : Ω → V → Bool)
    {o : V} (hl : ∀ i ∈ wins, d (x i) (y i) ≤ len i)
    (href : reference d x y len o wins o ≤ 4)
    {factor c : ℝ} (hf : 1 ≤ factor) (hc : 0 ≤ c)
    (hlocal : ∀ i ∈ wins, ∀ xs : List V, xs.Nodup → ok xs → (∀ v ∈ xs, C i v) →
      e.E (fun w => path d (x i) (xs.filter (A w)) (y i)) ≤ factor * len i + c) :
    e.E (fun w => path d o ((gs.flatMap Prod.snd).filter (A w)) o) ≤
      factor * 4 + wins.length * c := by
  have loc : ∀ i ∈ gs, e.E (fun w => path d (x i.1) (i.2.filter (A w)) (y i.1))
      ≤ factor * len i.1 + c := by
    intro i hi
    have hmem := sched.ordered.subset (List.mem_map.mpr ⟨i, hi, rfl⟩)
    exact hlocal i.1 hmem i.2 (group_nodup sched.distinct hi)
      (sched.valid i hi).1 (sched.valid i hi).2
  have h₁ := expected_schedule hd e A o o gs hf loc
  have h₂ := le_trans (restrict_ref hd sched.ordered hl o o) href
  have h₃ := sched.ordered.length_le
  rw [List.length_map] at h₃
  exact le_trans h₁ (add_le_add (mul_le_mul_of_nonneg_left h₂ (by linarith))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₃) hc))

/-- The easy windows implication, in finite form. Put a = 1/k and take
m = ceil(M/10000) windows. For the sampling premise use expansion_of_sample.
The two length tests on candidates are exactly the definition of W(x,y). -/
theorem easy_windows {C : J → V → Bool} {wins : List J} {free : List V}
    {a D t : ℝ} {g : ℕ} {o : V} (hd : Directed d) (h : Service e A p)
    (hf : free.Nodup) (ha : 0 < a) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hp : ∀ v, p v ≤ a) (he : Expands C p (g * a) wins free)
    (hl : ∀ i ∈ wins, d (x i) (y i) ≤ len i)
    (href : reference d x y len o wins o ≤ 4)
    (hback : ∀ i ∈ wins, d (y i) (x i) ≤ 2 * D)
    (hc : ∀ i ∈ wins, ∀ v, C i v → d (x i) v ≤ t ∧ d v (y i) ≤ t) :
    ∃ gs, Schedule C (fun ys => ys.length = g) wins free gs ∧
      wins.length * g ≤ 2 * (gs.flatMap Prod.snd).length ∧
      e.E (fun w => path d o ((gs.flatMap Prod.snd).filter (A w)) o) ≤
        4 + wins.length * (2*t*(g*a) + (D+t)*(g*a)^2) := by
  obtain ⟨gs, hg, hn⟩ := easy_assignments hf ha hp he
  refine ⟨gs, hg, hn, ?_⟩
  have hlocal : ∀ i ∈ wins, ∀ xs : List V, xs.Nodup → xs.length = g →
      (∀ v ∈ xs, C i v) → e.E (fun w => path d (x i) (xs.filter (A w)) (y i)) ≤
      1 * len i + (2*t*(g*a) + (D+t)*(g*a)^2) := by
    intro i hi xs hxs hg' hx
    have hx' := fun v hv => hc i hi v (hx v hv)
    have hiy := hl i hi
    have hi' : ∀ v ∈ xs, ∀ u ∈ xs, d v u ≤ 2*t + 2*D := by
      intro v hv u hu
      linarith [hd.triangle v (y i) u, hd.triangle (y i) (x i) u,
        (hx' v hv).2, (hx' u hu).1, hback i hi]
    have hnn := le_trans (hd.nonneg _ _) hiy
    have h₁ := expected_window h (t := t) (a := 2*t) hxs (by positivity)
      (by positivity) hiy (by linarith) (fun v hv => (hx' v hv).1)
      (fun v hv => (hx' v hv).2) hi'
    have h₂ := mass_cap (xs := xs) (fun v _ => hp v)
    rw [hg'] at h₂
    have h₃ := mul_le_mul h₂ h₂ (mass_nonneg h.nonneg xs) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h₂ ht, mul_le_mul_of_nonneg_left h₃ (add_nonneg hD ht)]
  simpa only [one_mul] using batch_cost hg hd e A hl href (le_refl 1) (by positivity) hlocal

/-- One light-remainder iteration, with explicit constants. -/
theorem light_windows {C : J → V → Bool} {wins : List J} {free : List V}
    {s : ℝ} {o : V} (hd : Directed d) (h : Service e A p)
    (hf : free.Nodup) (hs : 0 ≤ s) (hp : ∀ v, p v ≤ s)
    (he : Expands C p s wins free)
    (hl : ∀ i ∈ wins, d (x i) (y i) ≤ len i)
    (href : reference d x y len o wins o ≤ 4)
    (hdiam : ∀ i ∈ wins, ∀ v, C i v → ∀ u, C i u → d v u ≤ 8)
    (hc : ∀ i ∈ wins, ∀ v, C i v → d (x i) v + d v (y i) ≤ len i) :
    ∃ gs, Schedule C (fun ys => s ≤ mass p ys ∧ mass p ys ≤ 2*s) wins free gs ∧
      wins.length * s ≤ 2 * mass p (gs.flatMap Prod.snd) ∧
      e.E (fun w => path d o ((gs.flatMap Prod.snd).filter (A w)) o) ≤
        8 + wins.length * (16*s^2) := by
  obtain ⟨gs, hg, hn⟩ := light_assignments hf hs hp he
  refine ⟨gs, hg, hn, ?_⟩
  have hlocal : ∀ i ∈ wins, ∀ xs : List V, xs.Nodup →
      (s ≤ mass p xs ∧ mass p xs ≤ 2*s) → (∀ v ∈ xs, C i v) →
      e.E (fun w => path d (x i) (xs.filter (A w)) (y i)) ≤ 2 * len i + 16*s^2 := by
    intro i hi xs hxs hm hx
    have hiy : d (x i) (y i) ≤ 2 * len i := by linarith [hl i hi, hd.nonneg (x i) (y i)]
    have hx' := fun v hv => hc i hi v (hx v hv)
    have h₁ := expected_window h (t := len i) (a := 0) (D := 8) hxs (by norm_num)
      (le_refl 0) hiy (by linarith)
      (fun v hv => by linarith [hx' v hv, hd.nonneg v (y i)])
      (fun v hv => by linarith [hx' v hv, hd.nonneg (x i) v])
      (fun v hv u hu => hdiam i hi v (hx v hv) u (hx u hu))
    linarith [mul_le_mul hm.2 hm.2 (mass_nonneg h.nonneg xs) (by positivity)]
  have hb := batch_cost hg hd e A hl href (by norm_num : (1:ℝ) ≤ 2) (by positivity) hlocal
  linarith

end Service



section IndependentSample

/-- Independence of one coordinate and a threshold event involving other
coordinates. This follows from disjoint-coordinate independence. -/
structure Independent (e : Expectation Ω) (A : Ω → V → Bool) (p : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  separate : ∀ v (xs : List V), v ∉ xs → ∀ k : ℕ,
    e.prob (fun w => A w v = true ∧ k ≤ hitsIn (A w) xs) =
      p v * e.prob (fun w => k ≤ hitsIn (A w) xs)

variable {e : Expectation Ω} {A : Ω → V → Bool} {p : V → ℝ}

private theorem prob_count (xs : List V) (P : Ω → Prop) (b : ℝ)
    (h : ∀ v ∈ xs, e.prob (fun w => A w v = true ∧ P w) ≤ p v * b) :
    e.E (fun w => mass (bit A w) xs * indicator P w) ≤ mass p xs * b := by
  induction xs with
  | nil => simp [mass, e.const]
  | cons v vs ih =>
    have hh : (fun w => bit A w v * indicator P w) =
        indicator (fun w => A w v = true ∧ P w) := by
      funext w
      by_cases hv : A w v = true <;> by_cases hp : P w <;> simp [bit, indicator, hv, hp]
    simp only [mass, add_mul, e.add, hh]
    exact add_le_add (h v (by simp)) (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

/-- A factorial-moment style tail bound. If the threshold is L+k,
remove one success and lower the threshold by one at each step. -/
theorem independent_tail (h : Independent e A p) {s : ℝ} (hs : 0 ≤ s)
    {L : ℕ} (hL : 0 < L) (k : ℕ) (xs : List V) (hd : xs.Nodup)
    (hm : mass p xs ≤ L*s) :
    e.prob (fun w => L+k ≤ hitsIn (A w) xs) ≤ s^k := by
  classical
  induction k generalizing xs with
  | zero =>
    rw [pow_zero]
    refine le_trans (e.mono (g := fun _ => 1) ?_) (le_of_eq (e.const 1))
    intro w
    unfold indicator
    split <;> simp
  | succ k ih =>
    let P : Ω → Prop := fun w => L+k.succ ≤ hitsIn (A w) xs
    have hv : ∀ v ∈ xs, e.prob (fun w => A w v = true ∧ P w) ≤ p v * s^k := by
      intro v hv
      have hmass := mass_mono h.nonneg (hd.erase v) List.erase_subset
      have h₁ := ih (xs.erase v) (hd.erase v) (le_trans hmass hm)
      have h₂ := mul_le_mul_of_nonneg_left h₁ (h.nonneg v)
      have hnv : v ∉ xs.erase v := by simp [hd.mem_erase_iff]
      rw [← h.separate v (xs.erase v) hnv (L+k)] at h₂
      refine le_trans (prob_mono e ?_) h₂
      rintro w ⟨hact,hw⟩
      refine ⟨hact, ?_⟩
      have hc := mass_erase (bit A w) v hv
      have hb : bit A w v = 1 := by simp [bit, hact]
      rw [hb, active_count, active_count] at hc
      have hw' : (L:ℝ) + (k:ℝ) + 1 ≤ ((xs.filter (A w)).length : ℝ) := by
        have hh : L+k+1 ≤ (xs.filter (A w)).length := hw
        exact_mod_cast hh
      have hh : (L:ℝ) + (k:ℝ) ≤ (((xs.erase v).filter (A w)).length : ℝ) := by linarith
      unfold hitsIn
      exact_mod_cast hh
    have h₃ := prob_count (e := e) (p := p) (A := A) xs P _ hv
    have h₄ : ∀ w, (L:ℝ) * indicator P w ≤ mass (bit A w) xs * indicator P w := by
      intro w
      by_cases hw : P w
      · have hh : L ≤ (xs.filter (A w)).length := le_trans (Nat.le_add_right _ _) hw
        rw [active_count]
        simp only [indicator, if_pos hw, mul_one]
        exact_mod_cast hh
      · simp [indicator, hw]
    have h₅ := e.mono h₄
    rw [e.scale] at h₅
    apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ) by exact_mod_cast hL)
    change (L:ℝ) * e.E (indicator P) ≤ _
    rw [pow_succ', ← mul_assoc]
    exact le_trans h₅ (le_trans h₃ (mul_le_mul_of_nonneg_right hm (pow_nonneg hs k)))

/-- Finite form of the manuscript's simultaneous bound for independent
sampling. The exponent 50 instead of 100 is sufficient for the stated regime.
For arbitrary C₁ put s = C₁ ρ / 4. No tail estimate is assumed. -/
theorem simultaneous_independent (h : Independent e A p)
    {free : List V} (hd : free.Nodup) (C : J → V → Bool) (family : List J)
    {s : ℝ} (hs : 0 ≤ s) (hsmall : 2 * (family.length * s^50) ≤ 1) :
    e.prob (fun w => ¬ Simultaneous free C family p s (A w)) ≤
      2 * (family.length * s^50) := by
  apply simultaneous_bound e free C family p s A _ (pow_nonneg hs _) hsmall
  intro U hu r hr hm
  have hmass : mass p U ≤ ((50*r:ℕ):ℝ) * s := by
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg r) hs]
  have ht := independent_tail h hs (show 0 < 50*r by omega) (50*r) U (hd.sublist hu) hmass
  rw [show 50*r + 50*r = 100*r by omega, pow_mul] at ht
  exact ht

end IndependentSample
end Gap.Windows
end
