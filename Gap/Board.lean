import Gap.Good
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows Gap.Target.Input
variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k t : ℝ}
  {g N B r : ℕ} {b : ℕ → ℕ}

def subD (I : Instance ℕ) (s : List ℕ) : Gap.Directed (Customer s) ℝ where
  d := batchMetric I s
  self x := I.D.self x.val
  pos x y := I.D.pos x.val y.val
  tri x y z := I.D.tri x.val y.val z.val

abbrev GridData (s : List ℕ) (r B : ℕ) := Fin r → Fin B → ℕ → List (Customer s)
def row (N : ℕ) (X : GridData s r B) (i : Fin r) (a : Fin B) :=
  (List.range N).flatMap (X i a)
def rows (N : ℕ) (X : GridData s r B) :=
  (List.finRange r).flatMap fun i => (List.finRange B).flatMap (row N X i)

structure Board (c : Cells I s b N) (w : List ℕ) (rs : List (List ℕ))
    (X : GridData s r B) : Prop where
  nr : 1 ≤ r
  lim : r ≤ labels I
  nb : 1 ≤ B
  bound : (B:ℝ)*N ≤ 2*mass I.p s / N
  flat : (rows N X).map Subtype.val = rs.flatten
  cover : ∀ a j, j < N → ∀ v : Customer s, (∃ i, v ∈ X i a j) ↔
    v.val ∈ c.cell (a.val*N+j) ∧ v.val ∈ w
  cap : ∀ a j, j < N → (∑ i, (X i a j).length) ≤ 4*N

end Gap.Target
