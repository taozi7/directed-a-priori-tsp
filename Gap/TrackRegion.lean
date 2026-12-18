import Gap.Model
import Gap.Tracks
import Mathlib.Tactic.Positivity

/-!
# Region data constructed from lists of visits

The input is indexed by chronological track labels and zero-based cell indices.
Each label has its own prescribed filler for the case of an empty track.
-/

namespace Gap.Target

variable {V : Type} {r : ℕ}

/-- The region and its witnesses. The endpoint equalities use the filler
only when the corresponding list is empty. -/
structure TrackRegion (D : Directed V ℝ) (τ : ℝ) (N g : ℕ)
    (X : Fin r → ℕ → List V) (H : ℕ → V → Prop) (filler : Fin r → V) where
  cells : ℕ → Tracks.Cell (Fin r) V
  Z : ℕ → Fin r → V
  reg : Tracks.Region cells N Z D.d τ ((N : ℝ)^2 * τ)
  member : ∀ j, j < N → ∀ v, (cells j).member v ↔ H j v
  short : ∀ j, j < N → ∀ x y, (cells j).short x y ↔ D.d x y ≤ τ
  visits : ∀ j, j < N → ∀ i, (cells j).visits i ↔ X i j ≠ []
  first : ∀ j, j < N → ∀ i, (cells j).first i = (X i j).headD (filler i)
  last : ∀ j, j < N → ∀ i, (cells j).last i = (X i j).getLastD (filler i)
  route : ∀ j, j < N → ∀ i,
    Tracks.route D.d ((cells j).first i) (X i j) ((cells j).last i) ≤ τ
  enter : ∀ j, j < N → ∀ i, ∀ x ∈ X i j, D.d (Z j i) x ≤ τ
  leave : ∀ j, j < N → ∀ i, ∀ x ∈ X i j, D.d x ((cells j).last i) ≤ τ
  start : ∀ i, Z 0 i = ((List.range N).flatMap (X i)).headD (filler i)
  finish : ∀ i, Z N i = ((List.range N).flatMap (X i)).getLastD (filler i)
  empty : ∀ i, (List.range N).flatMap (X i) = [] → ∀ j, j ≤ N → Z j i = filler i
  long : ∀ j, j < N → ¬ (cells j).ordinary →
    ∃ i : Fin r, ∃ jobs : List V, jobs.length = 10*N*g ∧ jobs.Nodup ∧
      (∀ v ∈ jobs, H j v) ∧ walk D (Z j i) jobs (Z (j+1) i) ≤ 4 * ((N : ℝ)^2 * τ)


namespace TrackRegion

/-- Match the list length used in the cell lemma with the ambient route cost. -/
theorem route_walk (D : Directed V ℝ) (a b : V) (xs : List V) :
    Tracks.route D.d a xs b = walk D a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [Tracks.route, walk, ih]

private theorem inside_cons (D : Directed V ℝ) (a f : V) (xs : List V) :
    walk D a xs ((a :: xs).getLastD f) = Tracks.inside D.d (a :: xs) := by
  induction xs generalizing a with
  | nil => exact D.self a
  | cons x xs ih =>
    change D.d a x + walk D x xs ((x :: xs).getLastD f) =
      D.d a x + Tracks.inside D.d (x :: xs)
    rw [ih]

theorem inside_walk (D : Directed V ℝ) (f : V) (xs : List V) :
    walk D (xs.headD f) xs (xs.getLastD f) = Tracks.inside D.d xs := by
  cases xs with
  | nil => exact D.self f
  | cons a xs =>
    rw [List.headD_cons, walk, D.self, zero_add]
    exact inside_cons D a f xs

private theorem head_mem {xs : List V} (f : V) (ne : xs ≠ []) : xs.headD f ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons a xs => exact List.mem_cons_self

private theorem last_mem {xs : List V} (f : V) (ne : xs ≠ []) : xs.getLastD f ∈ xs := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast ne]
  exact List.getLast_mem ne

private theorem last_append {ys : List V} (xs : List V) (a f : V) (ne : ys ≠ []) :
    (xs ++ ys).getLastD a = ys.getLastD f := by
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append,
    List.getLast?_eq_getLast ne]
  rfl

private def flat (X : ℕ → List V) (j : ℕ) := (List.range j).flatMap X

private theorem flat_step (X : ℕ → List V) (j : ℕ) :
    flat X (j+1) = flat X j ++ X j := by
  simp [flat, List.range_succ]

private theorem flat_sub (X : ℕ → List V) {j N : ℕ} (h : j ≤ N) :
    (flat X j).Sublist (flat X N) :=
  (List.range_sublist.mpr h).flatMap X

private theorem piece_sub (X : ℕ → List V) {j N : ℕ} (h : j < N) :
    (X j).Sublist (flat X N) := by
  have sub := flat_sub X (show j+1 ≤ N from h)
  rw [flat_step] at sub
  exact (List.sublist_append_right _ _).trans sub

private theorem short_piece (D : Directed V ℝ) (X : ℕ → List V) (f : V)
    {τ : ℝ} {j N : ℕ} (h : j < N) (bound : Tracks.inside D.d (flat X N) ≤ τ) :
    Tracks.route D.d ((X j).headD f) (X j) ((X j).getLastD f) ≤ τ := by
  have md : Tracks.Metric D.d := ⟨D.self, D.pos, D.tri⟩
  have sub : [X j].flatten.Sublist (flat X N) := by
    rw [List.flatten_singleton]
    exact piece_sub X h
  have cost := Tracks.inside_budget md ((flat X N).headD f) ((flat X N).getLastD f) sub
  rw [route_walk, inside_walk] at cost ⊢
  simpa using cost.trans bound

/-- Until the first nonempty visit, the boundary remains at the start of the
whole track. It subsequently copies the last point of the prefix. -/
private def boundary (X : ℕ → List V) (f : V) (N j : ℕ) :=
  (flat X j).getLastD ((flat X N).headD f)

private theorem to_sample (D : Directed V ℝ) (X : ℕ → List V) (f : V)
    {τ : ℝ} {j N : ℕ} (h : j < N) (bound : Tracks.inside D.d (flat X N) ≤ τ)
    {x : V} (hx : x ∈ X j) : D.d (boundary X f N j) x ≤ τ := by
  let a := (flat X N).headD f
  let b := (flat X N).getLastD f
  have cost : walk D a (flat X N) b ≤ τ := (inside_walk D f _).le.trans bound
  by_cases empty : flat X j = []
  · unfold boundary
    rw [empty]
    exact (Route.prefix_le D a b _ (List.mem_cons_of_mem _ ((piece_sub X h).subset hx))).trans cost
  · have prev : boundary X f N j ∈ flat X j := last_mem a empty
    have sub := flat_sub X (show j+1 ≤ N from h)
    rw [flat_step] at sub
    have pair : [boundary X f N j, x].Sublist (flat X N) :=
      ((List.singleton_sublist.mpr prev).append (List.singleton_sublist.mpr hx)).trans sub
    have reduced := (Route.shortcut D pair a b).trans cost
    rw [walk, walk, walk] at reduced
    linarith only [reduced, D.pos a (boundary X f N j), D.pos x b]

end TrackRegion

open TrackRegion

/-- Construct the region from the actual reference lists. The only geometric
hypothesis is an internal length bound on each concatenated track. The filler
can be supplied separately for every label, so this also covers empty tracks. -/
theorem track_region (D : Directed V ℝ) (τ : ℝ) (N g : ℕ)
    (X : Fin r → ℕ → List V) (H : ℕ → V → Prop) (filler : Fin r → V)
    (hτ : 0 < τ) (hN : 1 ≤ N) (hg : 1 ≤ g) (hr : r * 10 * g ≤ N)
    (bound : ∀ i, Tracks.inside D.d ((List.range N).flatMap (X i)) ≤ τ)
    (mem : ∀ j, j < N → ∀ i, ∀ v ∈ X i j, H j v) :
    Nonempty (TrackRegion D τ N g X H filler) := by
  let η := (N : ℝ)^2 * τ
  have scale : τ ≤ η := by
    have one : (1 : ℝ) ≤ N := by simpa using (Nat.cast_le (α := ℝ)).mpr hN
    exact le_mul_of_one_le_left hτ.le (one_le_pow₀ one)
  have md : Tracks.Metric D.d := ⟨D.self, D.pos, D.tri⟩
  have piece (j : ℕ) (hj : j < N) (i : Fin r) :
      Tracks.route D.d ((X i j).headD (filler i)) (X i j) ((X i j).getLastD (filler i)) ≤ τ :=
    short_piece D (X i) (filler i) hj (bound i)
  let raw : ℕ → Tracks.Cell (Fin r) V := fun j => {
    member := H j
    visits := fun i => j < N ∧ X i j ≠ []
    first := fun i => (X i j).headD (filler i)
    last := fun i => (X i j).getLastD (filler i)
    short := fun x y => D.d x y ≤ τ
    ordinary := False
    endpoints := by
      intro i hi
      have path := piece j hi.1 i
      rw [route_walk] at path
      exact ⟨mem _ hi.1 i _ (head_mem _ hi.2), mem _ hi.1 i _ (last_mem _ hi.2),
        (Route.direct D _ _ (X i j)).trans path⟩
    diagonal := fun x => (D.self x).le.trans hτ.le }
  let cells := fun j => { raw j with
    ordinary := ∀ x y, Tracks.Local (raw j).U (raw j).short x y → D.d x y ≤ η }
  let Z := fun j i => boundary (X i) (filler i) N j
  have hits (j : ℕ) (hj : j < N) (i : Fin r) :
      (cells j).visits i ↔ X i j ≠ [] :=
    ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
  have enter (j : ℕ) (hj : j < N) (i : Fin r) (x : V) (hx : x ∈ X i j) :
      D.d (Z j i) x ≤ τ :=
    to_sample D (X i) (filler i) hj (bound i) hx
  have reg : Tracks.Region cells N Z D.d τ η := by
    refine ⟨md, hτ.le, scale, fun _ _ _ _ h => h, ?_, ?_, ?_, fun _ _ h => h⟩
    · intro j hj i hi
      exact enter j hj i _ (head_mem (filler i) ((hits j hj i).mp hi))
    · intro j hj i hi
      unfold Z boundary
      rw [flat_step]
      exact last_append _ _ (filler i) ((hits j hj i).mp hi)
    · intro j hj i hi
      have empty : X i j = [] := by
        by_contra ne
        exact hi ((hits j hj i).mpr ne)
      unfold Z boundary
      rw [flat_step, empty, List.append_nil]
  refine ⟨⟨cells, Z, reg, fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, hits,
    fun _ _ _ => rfl, fun _ _ _ => rfl, piece, enter, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j hj i x hx
    have path := piece j hj i
    rw [route_walk] at path
    exact (Route.suffix D _ _ _ (List.mem_cons_of_mem _ hx)).trans path
  · intro i
    rfl
  · intro i
    change (flat (X i) N).getLastD ((flat (X i) N).headD (filler i)) =
      (flat (X i) N).getLastD (filler i)
    cases flat (X i) N <;> rfl
  · intro i empty j hj
    change flat (X i) N = [] at empty
    have sub := flat_sub (X i) hj
    rw [empty] at sub
    unfold Z boundary
    rw [List.sublist_nil.mp sub, empty]
    rfl
  · intro j hj notOrdinary
    have enough : Fintype.card (Fin r) * (10*N*g) ≤ N^2 := by
      rw [Fintype.card_fin]
      calc
        _ = r*10*g*N := by ring
        _ ≤ N*N := Nat.mul_le_mul_right N hr
        _ = N^2 := (sq _).symm
    have scale' : ((N^2 : ℕ) : ℝ) * τ = η := by rw [Nat.cast_pow]
    rcases Tracks.long_or_short (cells j) md hτ.le (reg.edges j hj)
      (N^2) (10*N*g) enough (Nat.pow_pos hN) (by positivity) with long | short
    · obtain ⟨i, jobs, visit, nd, len, used, cost⟩ := long
      refine ⟨i, jobs, len, nd, fun v hv => (used v hv).2.1, ?_⟩
      rw [reg.leave j hj i visit]
      rw [route_walk, scale'] at cost
      have extra := Route.insert_front D (Z j i) ((cells j).first i) ((cells j).last i) jobs
      change _ ≤ 4 * η
      linarith only [extra, reg.enter j hj i visit, cost, scale]
    · rw [scale'] at short
      exact (notOrdinary short).elim

end Gap.Target
