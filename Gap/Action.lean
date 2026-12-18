import Gap.Board
import Gap.TrackRegion
import Gap.Realize

noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows Gap.Target.Input
open scoped Classical
variable {V : Type} {D : Directed V ℝ} {τ : ℝ} {N g r : ℕ} {X : Fin r → ℕ → List V}
  {H : ℕ → V → Prop} {filler : Fin r → V}
abbrev cls (A : TrackRegion D τ N g X H filler) (j : ℕ) :=
  Tracks.Same (Tracks.steps A.cells) N j
def Large (A : TrackRegion D τ N g X H filler) (R : ℝ) (j : ℕ) (i : Fin r) : Prop :=
  1+4/R < (Fintype.card {k : Fin r // cls A j i k} : ℝ)
def largeCount (A : TrackRegion D τ N g X H filler) (R : ℝ) (j : ℕ) :=
  ∑ i, if Large A R j i then (X i j).length else 0
def ActiveLayer (A : TrackRegion D τ N g X H filler) (R : ℝ) (j : ℕ) : Prop :=
  ∃ (a : Reset.Step (Fin r)) (jobs : Fin r → List V),
    Realize.Layer D ((N:ℝ)^2*τ) (H j) a (A.Z j) (A.Z (j+1)) jobs ∧
    (∑ i, a.w i) = 10 * (N:ℝ) * g ∧ (∀ i, cls A j i (a.p i)) ∧
    (∀ i, Large A R j i → a.p i = i)
end Gap.Target
