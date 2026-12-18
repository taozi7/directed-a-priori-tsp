import Gap.Realize
import Gap.Geometry

/-!
# From local tapes to the geometric alternative

A chronological embedding specifies occurrences of the entrances and exits of
the pieces on a reference walk. It does not specify any restored paths or
the output order of clients. Those are obtained from the weighted tapes.
-/

noncomputable section
namespace Gap.Chronology
open Gap.Model Gap.Windows Gap.Segments
open scoped Classical

section Embedding
variable {V K : Type} {D : Directed V ℝ} {a b : V} {xs ys : List V}

/-- Starting at a, read xs in order along ys. A boundary may be read again at
the current location without advancing the walk. This covers skipped cells and
shared exits and entrances without requiring distinct boundary occurrences. -/
inductive Trace : V → List V → List V → Prop
  | done (a : V) (ys : List V) : Trace a [] ys
  | skip {a x : V} {xs ys : List V} :
      Trace x xs ys → Trace a xs (x :: ys)
  | visit {a x : V} {xs ys : List V} :
      Trace x xs ys → Trace a (x :: xs) (x :: ys)
  | again {a : V} {xs ys : List V} :
      Trace a xs ys → Trace a (a :: xs) ys

theorem Trace.of_sublist (sub : xs.Sublist ys) (a : V) : Trace a xs ys := by
  induction sub generalizing a with
  | slnil => exact .done _ _
  | cons x _ ih => exact .skip (ih x)
  | cons₂ x _ ih => exact .visit (ih x)

theorem Trace.price (h : Trace a xs ys) (D : Directed V ℝ) (b : V) :
    walk D a xs b ≤ walk D a ys b := by
  induction h with
  | done a ys => exact Route.direct D a b ys
  | @skip a x xs ys _ ih =>
    exact (Route.insert_front D a x b xs).trans (add_le_add le_rfl ih)
  | visit _ ih => exact add_le_add le_rfl ih
  | again _ ih => simpa only [walk, D.self, zero_add] using ih

/-- The ordered entrance and exit pairs, with multiplicities retained. -/
def endpoints (start finish : K → V) (order : List K) : List V :=
  order.flatMap (fun i => [start i, finish i])

/-- Appending the terminal depot lets the last piece end at the depot itself. -/
def Embedded (D : Directed V ℝ) (o : V) (start finish : K → V) (order : List K) :=
  ∃ ref, walk D o ref o ≤ 4 ∧ Trace o (endpoints start finish order) (ref ++ [o])

theorem Embedded.bound {o : V} {start finish : K → V} {order : List K}
    (h : Embedded D o start finish order) :
    walk D o (endpoints start finish order) o ≤ 4 := by
  obtain ⟨ref, cost, tr⟩ := h
  apply (tr.price D o).trans
  rw [Segments.via o o o ref [], show walk D o [] o = 0 from D.self o, add_zero]
  exact cost

/-- Keep only boundary occurrences in the reference list. Between pieces use
an empty gap. Each piece itself uses a restored path with exactly those ends.
The concatenation fixes the complete service sequence at once. -/
theorem plan {N : ℕ} {η : ℝ} {start finish : K → V} {paths : K → List (Step V)}
    (steps : ∀ i, Steps D η (start i) (paths i) (finish i))
    (size : ∀ i, (paths i).length ≤ N) (order : List K) (a b : V) :
    Plan D N η a (endpoints start finish order) b
      (order.flatMap (fun i => selected (paths i))) := by
  induction order generalizing a with
  | nil => exact .gap a b []
  | cons i order ih =>
    exact .join (.gap a (start i) [])
      (.join (.track [] (size i) (steps i)) (ih (finish i)))

end Embedding

/-- C indexes small classes within intervals J in regions R. A piece is one
path in one such class. The scalar bounds apply before restoration. -/
structure Certificate (I : Instance ℕ) (o : ℕ) (s : List ℕ) (k : ℝ) (g : ℕ)
    (C J R : Type) [Fintype C] [Fintype J] [Fintype R] where
  N : ℕ
  η : ℝ
  Q : ℝ
  P : ℝ
  pos : 1 ≤ N
  nonneg : 0 ≤ η
  qnonneg : 0 ≤ Q
  pnonneg : 0 ≤ P
  interval : C → J
  region : J → R
  regions : (Fintype.card R : ℝ) ≤ 3 * mass I.p s / (N : ℝ)^2
  intervals : ∀ r, ((Finset.univ.filter fun j => region j = r).card : ℝ) ≤ 2*Q^2+1
  classes : ∀ j, ((Finset.univ.filter fun c => interval c = j).card : ℝ) ≤ Q
  scale : 960 * (2*Q^2+1) * Q * P ≤ N
  q : C → ℕ
  tape : ∀ c, Reset.Tape (Fin (q c))
  short : ∀ c, (tape c).length ≤ N
  small : ∀ c, (10:ℝ)^q c ≤ P
  step : ∀ c, ∀ t ∈ tape c, (∑ x, t.w x) ≤ (10:ℝ)*N*g
  lower : 5 * mass I.p s * g / 16 ≤ ∑ c, Reset.total Finset.univ (tape c)
  upper : (∑ c, Reset.total Finset.univ (tape c)) ≤ 20 * mass I.p s * g
  start : Realize.Piece q → ℕ
  finish : Realize.Piece q → ℕ
  pools : C → ℕ → Prop
  inside : ∀ c v, pools c v → v ∈ s
  disjoint : ∀ i j v, pools i v → pools j v → i = j
  local_steps : ∀ c, Realize.Local I.D η (pools c) (tape c)
    (fun x => start ⟨c,x⟩) (fun x => finish ⟨c,x⟩)
  order : List (Realize.Piece q)
  once : order.Nodup
  all : ∀ i, i ∈ order
  chronological : Embedded I.D o start finish order
  price : 100*N*η*mass I.p s*g/k ≤ 1

/-- A sufficient geometric input for the rich-cell branch.
The finite index types and their sizes can depend on the instance. -/
def RichData (I : Instance ℕ) (o : ℕ) (s : List ℕ) (k : ℝ) (g : ℕ) : Prop :=
  ∃ (C J R : Type) (c : Fintype C) (j : Fintype J) (r : Fintype R),
    Nonempty (@Certificate I o s k g C J R c j r)

variable {I : Instance ℕ} {o : ℕ} {s : List ℕ} {T L k : ℝ} {g : ℕ}

/-- The restored walk, client list and its quantitative guarantees are outputs. -/
theorem restored (d : RichData I o s k g) : Target.Restored I o s k g := by
  obtain ⟨C, J, R, c, j, r, ⟨w⟩⟩ := d
  have hN : (0:ℝ) < w.N := Nat.cast_pos.mpr w.pos
  obtain ⟨paths, steps, len, inside, lists⟩ := Realize.rich
    (start := w.start) (finish := w.finish)
    (mass_nonneg I.pos s) hN w.qnonneg w.pnonneg (Nat.cast_nonneg g)
    w.interval w.region w.regions w.intervals w.classes w.scale w.tape
    w.small w.step w.lower w.upper w.disjoint w.local_steps
  obtain ⟨nd, lo, hi⟩ := lists w.order w.once w.all
  have size (i : Realize.Piece w.q) : (paths i).length ≤ w.N :=
    (len i).trans_le (w.short i.1)
  refine ⟨w.N, w.η, endpoints w.start w.finish w.order, _,
    plan steps size w.order o o, w.nonneg, w.pos, w.chronological.bound,
    ?_, nd, lo, hi, w.price⟩
  intro v hv
  obtain ⟨i, _, mem⟩ := List.mem_flatMap.mp hv
  exact w.inside i.1 v (inside i v mem)

theorem success (h : Target.Input I o s T L k g) (d : RichData I o s k g) :
    Target.Success I o s L k g :=
  Target.restored_success h (restored d)

end Gap.Chronology
