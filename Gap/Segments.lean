import Gap.Model

/-!
# Interface for a restored track

A step records the right boundary vertex and its designated *occurrences*.
A sublist can be any subset of them in their fixed relative order.
-/
noncomputable section
namespace Gap.Segments
variable {V : Type}
structure Step (V : Type) where
  stop : V
  clients : List V

def selected (l : List (Step V)) := l.flatMap Step.clients

def Cheap (D : Directed V ℝ) (η : ℝ) (a : V) (t : Step V) : Prop :=
  ∀ xs, xs.Sublist t.clients → walk D a xs t.stop ≤ (4 + (xs.length : ℝ))*η

inductive Steps (D : Directed V ℝ) (η : ℝ) : V → List (Step V) → V → Prop
  | nil (a : V) : Steps D η a [] a
  | cons {a b : V} {t : Step V} {ts : List (Step V)} :
      Cheap D η a t → Steps D η t.stop ts b → Steps D η a (t :: ts) b
end Gap.Segments
