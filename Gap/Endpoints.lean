import Gap.Board
import Gap.Chronology

/-!
# Endpoints along the chronological board

Each track is read through the regions in order. Empty pieces use the
current customer for both boundaries. Before the first nonempty piece
the initial location is the first customer of the light reference tour.
A trace allows repeated boundary occurrences at zero additional cost.
-/

namespace Gap.Target
open Gap.Model Gap.Windows Gap.Target.Input Gap.Chronology

def pieces (r B : ℕ) : List (Fin r × Fin B) :=
  (List.finRange r).flatMap fun i => (List.finRange B).map fun a => (i,a)

theorem pieces_nd (r B : ℕ) : (pieces r B).Nodup :=
  (List.nodup_finRange r).product (List.nodup_finRange B)

theorem pieces_all {r B : ℕ} (p : Fin r × Fin B) : p ∈ pieces r B :=
  List.mem_product.mpr ⟨List.mem_finRange p.1,List.mem_finRange p.2⟩

theorem region_sublist {r B : ℕ} (a : Fin B) :
    ((List.finRange r).map fun i => (i,a)).Sublist (pieces r B) := by
  unfold pieces
  induction List.finRange r with
  | nil => exact .slnil
  | cons i is ih =>
    have hu : [(i,a)].Sublist ((List.finRange B).map fun b => (i,b)) :=
      List.singleton_sublist.mpr (List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩)
    exact hu.append ih

private theorem trace_last {V W : Type} (φ : V → W) (x : V) (l : List V) {xs ys : List W}
    (h : Trace (φ (l.getLastD x)) xs ys) :
    Trace (φ x) (φ (l.getLastD x)::xs) (l.map φ ++ ys) := by
  induction l generalizing x with
  | nil => exact .again h
  | cons v vs ih =>
    rw [List.getLastD_cons] at h ⊢
    exact .skip (ih v h)

private def pairAt {K V W : Type} (φ : V → W) (part : K → List V) (f : K → V) (i : K) :=
  [φ ((part i).headD (f i)), φ ((part i).getLastD (f i))]

/-- The default for each piece is chosen at its entrance. A nonempty
piece updates the current location to its last customer. -/
private theorem choose_defaults {K V W : Type} [DecidableEq K]
    (φ : V → W) (part : K → List V) (order : List K) (nd : order.Nodup) (x : V) :
    ∃ f : K → V, Trace (φ x) (order.flatMap (pairAt φ part f))
      ((order.flatMap part).map φ) := by
  induction order generalizing x with
  | nil => exact ⟨fun _ => x, .done _ _⟩
  | cons i is ih =>
    obtain ⟨hnot,htail⟩ := List.nodup_cons.mp nd
    obtain ⟨f,hf⟩ := ih htail ((part i).getLastD x)
    let g := fun j => if j = i then x else f j
    have htail' : is.flatMap (pairAt φ part g) = is.flatMap (pairAt φ part f) := by
      apply List.flatMap_congr
      intro j hj
      have hne : j ≠ i := fun e => hnot (e ▸ hj)
      simp [pairAt,g,hne]
    refine ⟨g,?_⟩
    rw [List.flatMap_cons,htail',List.flatMap_cons,List.map_append,pairAt,
      show g i = x by simp [g]]
    cases he : part i with
    | nil =>
      rw [he,List.getLastD_nil] at hf
      exact .again (.again hf)
    | cons v vs =>
      rw [he,List.getLastD_cons] at hf
      rw [List.getLastD_cons]
      exact .visit (trace_last φ v vs hf)

variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {b : ℕ → ℕ} {N r B : ℕ}
  {c : Cells I s b N} {rs : List (List ℕ)} {X : GridData s r B}

theorem pieces_rows (N : ℕ) (X : GridData s r B) :
    (pieces r B).flatMap (fun p => row N X p.1 p.2) = rows N X := by
  simp only [pieces,rows,List.flatMap_assoc,List.flatMap_map]

/-- One common choice of fillers simultaneously bounds the full walk
and the subsequence of all endpoint pairs belonging to any one region. -/
theorem board_endpoints (board : Board c w rs X) (runs : Runs c o w (mass I.p s) rs)
    (hm : 0 < mass I.p s) :
    ∃ f : Fin r → Fin B → Customer s,
      let x := fun i a => ((row N X i a).headD (f i a)).val
      let y := fun i a => ((row N X i a).getLastD (f i a)).val
      walk I.D o ((pieces r B).flatMap fun p => [x p.1 p.2,y p.1 p.2]) o ≤ 4 ∧
      ∀ a, walk I.D o ((List.finRange r).flatMap fun i => [x i a,y i a]) o ≤ 4 := by
  have hne : rows N X ≠ [] := by
    intro he
    have h := runs.many
    rw [← board.flat,he,List.map_nil,List.length_nil,Nat.cast_zero] at h
    linarith
  obtain ⟨v,vs,hv⟩ := List.exists_cons_of_ne_nil hne
  let part := fun p : Fin r × Fin B => row N X p.1 p.2
  obtain ⟨f,hf⟩ := choose_defaults Subtype.val part (pieces r B) (pieces_nd r B) v
  let ends := pairAt Subtype.val part f
  have hfull : walk I.D o ((pieces r B).flatMap ends) o ≤ 4 := by
    have hprice := hf.price I.D o
    have he : (pieces r B).flatMap part = rows N X := pieces_rows N X
    rw [he,hv,List.map_cons,walk,I.D.self,zero_add] at hprice
    have hs := runs.short
    rw [← board.flat,hv,List.map_cons,walk] at hs
    exact (Route.insert_front I.D o v.val o _).trans
      ((add_le_add le_rfl hprice).trans hs)
  refine ⟨fun i a => f (i,a),hfull,?_⟩
  intro a
  have hs := (region_sublist (r := r) a).flatMap ends
  rw [List.flatMap_map] at hs
  exact (Route.shortcut I.D hs o o).trans hfull

end Gap.Target
