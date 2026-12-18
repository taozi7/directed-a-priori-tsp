import Gap.Far
import Gap.Windows

/-!
# Local batch target

This file specifies the local statement proved in Gap.Extraction in the real product model.
The log factor is dyadic and the price inequality is multiplied by k²L.
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows

structure Input (I : Instance ℕ) (o : ℕ) (s : List ℕ) (T L k : ℝ) (g : ℕ) : Prop where
  normalized : B I = 1
  depot : o ∈ I.vertices
  certain : I.p o = 1
  distinct : s.Nodup
  clients : s ⊆ I.vertices
  miss : o ∉ s
  near : ∀ v ∈ s, Far.radius I o v ≤ 4
  large : 400 ≤ T
  growth : 128 ≤ L
  comparison : L ≤ T
  log : L = ((Nat.log 2 I.vertices.length):ℝ)
  size : (I.vertices.length:ℝ) ≤ T^3*L
  tight : T^3*L ≤ 8*(I.vertices.length:ℝ)
  lower : T ≤ k
  upper : k ≤ 2*T*L
  band : ∀ v ∈ s, 1/(2*k) < I.p v ∧ I.p v ≤ 1/k
  enough : T^2/L^8 ≤ mass I.p s
  positive : 1 ≤ g
  small : (g:ℝ) ≤ L^12

def u (g : ℕ) : ℝ := ((1+Nat.log 2 g : ℕ):ℝ)

def Success (I : Instance ℕ) (o : ℕ) (s : List ℕ) (L k : ℝ) (g : ℕ) : Prop :=
  ∃ l : List ℕ, l ⊆ s ∧ l.Nodup ∧ mass I.p s * g ≤ 20000*(l.length:ℝ) ∧
    depotCost I o l * (k^2*L) ≤ 100000000 * (k^2*L + mass I.p s * (g:ℝ)^2 * u g)

def BatchLemma : Prop :=
  ∃ L₀ : ℕ, ∀ (I : Instance ℕ) (o : ℕ) (s : List ℕ) (T L k : ℝ) (g : ℕ),
    (L₀:ℝ) ≤ L → Input I o s T L k g → Success I o s L k g

end Gap.Target
end
