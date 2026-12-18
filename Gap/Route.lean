import Std

/-!
# Directed walks and realized tours

Pure Lean core. A cost structure needs only the additive order laws used below.
There is no symmetry assumption and no positivity assumption off the diagonal.
The real instance of the type class is given in Model.lean.
-/
namespace Gap

class Cost (R : Type) [Zero R] [Add R] [LE R] : Prop where
  refl : ∀ x : R, x ≤ x
  trans : ∀ {x y z : R}, x ≤ y → y ≤ z → x ≤ z
  add : ∀ {x y u v : R}, x ≤ y → u ≤ v → x + u ≤ y + v
  assoc : ∀ x y z : R, x + y + z = x + (y + z)
  comm : ∀ x y : R, x + y = y + x
  add_zero : ∀ x : R, x + 0 = x

variable {V R : Type} [Zero R] [Add R] [LE R] [Cost R]

structure Directed (V R : Type) [Zero R] [Add R] [LE R] where
  d : V → V → R
  self : ∀ v, d v v = 0
  pos : ∀ v w, 0 ≤ d v w
  tri : ∀ v w z, d v z ≤ d v w + d w z

/-- Edge sum from a to b through all occurrences of a specified list. -/
def walk (D : Directed V R) (a : V) (visits : List V) (b : V) : R :=
  match visits with
  | [] => D.d a b
  | x :: xs => D.d a x + walk D x xs b

def cycle (D : Directed V R) : List V → R
  | [] => 0
  | x :: xs => walk D x xs x

def copies (x : R) : Nat → R
  | 0 => 0
  | n+1 => x + copies x n

namespace Route
open Cost
variable (D : Directed V R)
theorem zero_add (x : R) : 0 + x = x := by rw [comm, add_zero]
theorem extra {x y : R} (h : 0 ≤ y) : x ≤ x + y := by
  have hh := Cost.add (refl x) h
  rw [add_zero] at hh
  exact hh

theorem nonneg (a b : V) (xs : List V) : 0 ≤ walk D a xs b := by
  induction xs generalizing a with
  | nil => exact D.pos _ _
  | cons x xs ih =>
    have h := Cost.add (D.pos a x) (ih x)
    rw [add_zero] at h
    exact h

theorem cycle_nonneg (xs : List V) : 0 ≤ cycle D xs := by
  cases xs with
  | nil => exact refl _
  | cons x xs => exact nonneg D x x xs

theorem insert_front (a x b : V) (xs : List V) :
    walk D a xs b ≤ D.d a x + walk D x xs b := by
  cases xs with
  | nil => exact D.tri _ _ _
  | cons y ys =>
    simp only [walk]
    rw [← assoc]
    exact Cost.add (D.tri a x y) (refl _)

/-- Lemma 3.1, with designated occurrences expressed as a sublist witness. -/
theorem shortcut {xs ys : List V} (h : xs.Sublist ys) (a b : V) :
    walk D a xs b ≤ walk D a ys b := by
  induction h generalizing a with
  | slnil => exact refl _
  | @cons xs ys x _ ih =>
    exact Cost.trans (ih a) (insert_front D a x b ys)
  | @cons₂ xs ys x _ ih => exact Cost.add (refl _) (ih x)

theorem direct (a b : V) (xs : List V) : D.d a b ≤ walk D a xs b :=
  shortcut D (List.nil_sublist xs) a b

theorem chain (a b c : V) (xs ys : List V) :
    walk D a (xs ++ ys) c ≤ walk D a xs b + walk D b ys c := by
  induction xs generalizing a with
  | nil => exact insert_front D a b c ys
  | cons x xs ih =>
    simp only [List.cons_append, walk]
    rw [assoc]
    exact Cost.add (refl _) (ih x)

theorem depot_concat (active : V → Bool) (o : V) (xs ys : List V) :
    walk D o ((xs ++ ys).filter active) o ≤
      walk D o (xs.filter active) o + walk D o (ys.filter active) o := by
  rw [List.filter_append]
  exact chain D o o o _ _

/-- Every subproblem of the form a--xs--b has nonnegative prefix_le
and suffix lengths. The two estimates allow repeated vertices. -/
theorem prefix_le {x : V} (a b : V) (xs : List V) (hx : x ∈ a :: xs) :
    D.d a x ≤ walk D a xs b := by
  induction xs generalizing a with
  | nil =>
    have : x = a := by simpa using hx
    rw [this, D.self]
    exact nonneg _ _ _ _
  | cons v vs ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · rw [D.self]
      exact nonneg _ _ _ _
    · exact Cost.trans (D.tri a v x) (Cost.add (refl _) (ih v ht))

theorem suffix {x : V} (a b : V) (xs : List V) (hx : x ∈ a :: xs) :
    D.d x b ≤ walk D a xs b := by
  induction xs generalizing a with
  | nil =>
    have : x = a := by simpa using hx
    rw [this]
    exact refl _
  | cons v vs ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact direct D _ _ _
    · exact Cost.trans (ih v ht) (by rw [walk, comm]; exact extra (D.pos _ _))

/-- The wrap-around case is essential for asymmetric distances. -/
theorem arc_closed {x y : V} (a b : V) (xs : List V)
    (hx : x ∈ a :: xs) (hy : y ∈ a :: xs) :
    D.d x y ≤ walk D a xs b + D.d b a := by
  induction xs generalizing a with
  | nil =>
    have h : x = a := by simpa using hx
    rw [h]
    exact Cost.trans (prefix_le D a b [] hy) (extra (D.pos _ _))
  | cons v vs ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Cost.trans (prefix_le D _ b _ hy) (extra (D.pos _ _))
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Cost.trans (D.tri x b _) (Cost.add (suffix D _ b _ hx) (refl _))
    · refine Cost.trans (ih v hx' hy') ?_
      have hm := Cost.add (refl (walk D v vs b)) (D.tri b a v)
      refine Cost.trans hm ?_
      rw [walk, ← assoc, comm _ (D.d a v), ← assoc]
      exact refl _

theorem arc_cycle {x y : V} {xs : List V} (hx : x ∈ xs) (hy : y ∈ xs) :
    D.d x y ≤ cycle D xs := by
  cases xs with
  | nil => simp at hx
  | cons a vs =>
    have h := arc_closed D a a vs hx hy
    rw [D.self, add_zero] at h
    exact h

theorem walk_bound (a b : V) (xs ys : List V) (ha : a ∈ ys)
    (hb : b ∈ ys) (sub : ∀ x ∈ xs, x ∈ ys) :
    walk D a xs b ≤ copies (cycle D ys) (xs.length+1) := by
  induction xs generalizing a with
  | nil =>
    simp only [walk, List.length_nil, copies, add_zero]
    exact arc_cycle D ha hb
  | cons x xs ih =>
    have hx := sub x (by simp)
    exact Cost.add (arc_cycle D ha hx)
      (ih x hx fun z hz => sub z (List.mem_cons_of_mem _ hz))

theorem any_order {xs ys : List V} (h : xs.Perm ys) :
    cycle D xs ≤ copies (cycle D ys) xs.length := by
  cases xs with
  | nil => exact refl _
  | cons x xs =>
    have hh : x ∈ ys := h.mem_iff.mp (by simp)
    exact walk_bound D x x xs ys hh hh (fun z hz => h.mem_iff.mp (List.mem_cons_of_mem _ hz))

theorem copies_mono {x : R} (hx : 0 ≤ x) {n m : Nat} (h : n ≤ m) :
    copies x n ≤ copies x m := by
  induction h with
  | refl => exact refl _
  | @step k _ ih =>
    exact Cost.trans ih (by change copies x k ≤ x + copies x k; rw [comm]; exact extra hx)

theorem realized_bound {xs : List V} (active : V → Bool) (ys : List V)
    (perm : (xs.filter active).Perm ys) :
    cycle D (xs.filter active) ≤ copies (cycle D ys) xs.length :=
  Cost.trans (any_order D perm) (copies_mono (cycle_nonneg D ys) (List.length_filter_le ..))

end Route
end Gap
