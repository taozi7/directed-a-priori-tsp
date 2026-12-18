import Gap.Model
import Gap.Occupancy

/-!
# Bridge between the explicit Bernoulli recursion and the occupancy argument

In particular the independence field of Law is derived for all disjoint
coordinate sets and events. It is not a hypothesis on a sample-dependent
choice. A support is enumerated once. Coordinates outside it are always false.
-/
noncomputable section
open scoped Classical
namespace Gap.Model
open Gap.Occupancy
variable {V : Type} [DecidableEq V]

def trial (v : V) (ys : List V) : Bool := decide (v ∈ ys)

def event (E : List V → Prop) (ys : List V) : ℝ :=
  if E ys then 1 else 0

def prob (p : V → ℝ) (l : List V) (E : List V → Prop) :=
  mean p l (event E)

def shift (x : V) (E : List V → Prop) : List V → Prop :=
  fun ys => E (x :: ys)

theorem shift_uses {s : Finset V} {E : List V → Prop} (x : V) (h : Uses trial s E) :
    Uses trial s (shift x E) := by
  intro l r e
  apply h
  intro v hv
  by_cases a : v = x
  · subst v; simp [trial]
  · simpa [trial, a] using e v hv

theorem shift_eq {s : Finset V} {E : List V → Prop} {x : V} (hx : x ∉ s)
    (h : Uses trial s E) : shift x E = E := by
  funext l
  apply propext
  apply h
  intro v hv
  have hn : v ≠ x := fun he => hx (he ▸ hv)
  simp [trial, hn]

theorem prob_independent (p : V → ℝ) (l : List V)
    {s t : Finset V} (hd : Disjoint s t)
    {E F : List V → Prop} (he : Uses trial s E) (hf : Uses trial t F) :
    prob p l (fun w => E w ∧ F w) = prob p l E * prob p l F := by
  induction l generalizing E F with
  | nil =>
    by_cases e : E [] <;> by_cases f : F [] <;> simp [event, prob, mean, e, f]
  | cons x xs ih =>
    have expand (G : List V → Prop) :
        prob p (x :: xs) G = (1-p x)*prob p xs G + p x*prob p xs (shift x G) := rfl
    have hx : shift x (fun w => E w ∧ F w) =
        (fun w => shift x E w ∧ shift x F w) := rfl
    rw [expand, expand E, expand F, hx, ih he hf,
      ih (shift_uses x he) (shift_uses x hf)]
    by_cases a : x ∈ s
    · rw [shift_eq (Finset.disjoint_left.mp hd a) hf]; ring
    · rw [shift_eq a he]; ring

omit [DecidableEq V] in
theorem prob_nonneg (I : Instance V) (E : List V → Prop) :
    0 ≤ prob I.p I.vertices E := by
  rw [← mean_const I.p I.vertices 0]
  apply mean_mono I I.vertices
  intro w
  unfold event
  split <;> simp

def law (I : Instance V) : Law V (List V) where
  X := trial
  P := prob I.p I.vertices
  nonneg := prob_nonneg I
  sure := by
    have h : event (V := V) (fun _ => True) = fun _ => (1:ℝ) := by
      funext w; simp [event]
    rw [prob, h, mean_const]
  mono := by
    intro E F h
    apply mean_mono I I.vertices
    intro w
    by_cases e : E w
    · simp [event, e, h w e]
    · unfold event; rw [if_neg e]; split <;> simp
  union_le := by
    intro E F
    unfold prob
    rw [← mean_add]
    apply mean_mono I I.vertices
    intro w
    by_cases e : E w <;> by_cases f : F w <;> simp [event, e, f]
  compl := by
    intro E
    apply eq_sub_of_add_eq
    unfold prob
    rw [← mean_add]
    have h : (fun w => event (fun x => ¬ E x) w + event E w) = fun _ => (1:ℝ) := by
      funext w; by_cases e : E w <;> simp [event, e]
    rw [h, mean_const]
  indep := by
    intro s t E F hd he hf
    exact prob_independent _ _ hd he hf

theorem coin (p : V → ℝ) (l : List V) (u : V) (nd : l.Nodup) (hu : u ∈ l) :
    prob p l (fun s => trial u s = true) = p u := by
  induction l with
  | nil => simp at hu
  | cons x xs ih =>
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp nd
    have eq (G : List V → Prop) :
        prob p (x :: xs) G = (1 - p x) * prob p xs G + p x * prob p xs (shift x G) := rfl
    rw [eq]
    by_cases h : u = x
    · subst x
      have h0 : prob p xs (fun s => trial u s = true) = 0 := by
        refine (mean_congr p xs _ (fun _ => 0) ?_).trans (mean_const p xs 0)
        intro s hs
        have a : u ∉ s := fun e => hx (hs.subset e)
        simp [event, trial, a]
      have h1 : prob p xs (shift u (fun s => trial u s = true)) = 1 := by
        refine (mean_congr p xs _ (fun _ => 1) ?_).trans (mean_const p xs 1)
        intro s hs
        simp [event, trial, shift]
      rw [h0, h1]; ring
    · have hshift : shift x (fun s => trial u s = true) = (fun s => trial u s = true) := by
        funext w; simp [shift, trial, h]
      rw [hshift, ih hnd ((List.mem_cons.mp hu).resolve_left h)]; ring

theorem actual_p (I : Instance V) {v : V} (h : v ∈ I.vertices) :
    (law I).p v = I.p v := coin I.p I.vertices v I.nodup h

/-- Specialization of the uniform occupancy theorem to the recursion used in
the expected tour cost. The poor-description and witness obligations are explicit. -/
theorem product_uniform {D J : Type} (I : Instance V) (a : Scale)
    (S : Finset D) (desc : D → Description J V)
    (poor : ∀ i ∈ S, (law I).Poor a (desc i)) (bad : List V → Prop)
    (cover : ∀ ω, bad ω → ∃ i ∈ S, (law I).joint a (desc i) ω) :
    prob I.p I.vertices bad ≤ S.card * (a.ε + a.ε + (1 - a.δ) ^ a.B) :=
  (law I).uniform a S desc poor bad cover
end Gap.Model
