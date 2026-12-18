import Gap.Batch
import Gap.Service
import Gap.WindowProduct
import Mathlib.Tactic.FieldSimp

/-!
# The geometric alternative suffices for the local batch lemma

Gap.Extraction proves `Geometry`. Its first branch asks for a
combinatorial plan at the original endpoints. Its second branch concerns
the probability of finding enough short windows, with no prescribed tour
or choice of windows before the sample. Neither branch assumes the final
expected cost. The two cost deductions and their common conclusion are
proved below.
-/

noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows

/-- A restored plan with enough distinct clients. The list is fixed
before the service sample is drawn. -/
def Restored (I : Instance ℕ) (o : ℕ) (s : List ℕ) (k : ℝ) (g : ℕ) : Prop :=
  let M := mass I.p s
  ∃ (N : ℕ) (η : ℝ) (ref l : List ℕ),
    Segments.Plan I.D N η o ref o l ∧ 0 ≤ η ∧ 1 ≤ N ∧
    walk I.D o ref o ≤ 4 ∧ l ⊆ s ∧ l.Nodup ∧
    M * g / 8 ≤ l.length ∧ (l.length:ℝ) ≤ 20*M*g ∧
    100*N*η*M*g/k ≤ 1

def diameter (L : ℝ) (g : ℕ) := 100000000 * u g / L

/-- The packed walk is a shortcut of the chosen tour. The implication
from a sublist of a tour to this predicate uses `Model.pack_of_tour`. -/
def WindowEvent (I : Instance ℕ) (o : ℕ) (s : List ℕ) (t D : ℝ) (w : List ℕ) : Prop :=
  ∃ wins : List (ℕ × ℕ), ∃ inside : ℕ × ℕ → List ℕ,
    Packed I o s w wins inside ∧ mass I.p s ≤ 10000 * wins.length ∧
    (∀ i ∈ wins, span I inside i ≤ t) ∧
    (∀ i ∈ wins, I.D.d i.2 i.1 ≤ 2 * D)

/-- The probability of the window event need only exceed the quantitative
exception from the simultaneous sampling lemma. -/
def ManyWindows (I : Instance ℕ) (o : ℕ) (s : List ℕ) (L k : ℝ) (g : ℕ) : Prop :=
  let M := mass I.p s
  let a := 1/k
  let ε := 2 * ((s.length:ℝ)^2 * (g*a)^50)
  ∃ t : ℝ, 0 ≤ t ∧ 2 ≤ M ∧ ε ≤ 1 ∧ g*a ≤ 1 ∧ t*M*(g*a) ≤ 1 ∧
    ε < prob I.p I.vertices (WindowEvent I o s t (diameter L g))

/-- Geometric alternative. A proof must work uniformly above
one fixed lower threshold on the dyadic logarithm. -/
def Geometry : Prop :=
  ∃ L₀ : ℕ, ∀ (I : Instance ℕ) (o : ℕ) (s : List ℕ) (T L k : ℝ) (g : ℕ),
    (L₀:ℝ) ≤ L → Input I o s T L k g →
      Restored I o s k g ∨ ManyWindows I o s L k g

variable {I : Instance ℕ} {o : ℕ} {s : List ℕ} {T L k : ℝ} {g : ℕ}

theorem restored_success (h : Input I o s T L k g) (hr : Restored I o s k g) :
    Success I o s L k g := by
  obtain ⟨N,η,ref,l,plan,hη,hn,base,sub,nd,number,cap,small⟩ := hr
  have hk : 0 < k := by linarith [h.large,h.lower]
  have hL : 0 < L := by linarith [h.growth]
  have price := Segments.expected_price plan hη hn base (sub.trans h.clients) hk
    (fun v hv => (h.band v (sub hv)).2) cap
  have smallCost : depotCost I o l ≤ 5 := by linarith only [price,small]
  have hm := mass_nonneg I.pos s
  have hu : 0 ≤ u g := Nat.cast_nonneg _
  refine ⟨l, sub, nd, ?_, ?_⟩
  · linarith only [number, Nat.cast_nonneg (α:=ℝ) l.length]
  · have hn' : 0 ≤ k^2*L := by positivity
    have hz : 0 ≤ mass I.p s * (g:ℝ)^2 * u g := by positivity
    linarith only [hn', hz, mul_le_mul_of_nonneg_right smallCost hn']

private theorem window_price {C M : ℝ} (hL : 0 < L) (hk : 0 < k)
    (h : C ≤ 7 + M * diameter L g * (g*(1/k))^2) :
    C * (k^2 * L) ≤ 100000000 * (k^2 * L + M * (g:ℝ)^2 * u g) := by
  have he : M * diameter L g * (g*(1/k))^2 * (k^2*L) =
      100000000 * (M * (g:ℝ)^2 * u g) := by
    unfold diameter
    field_simp
    ring
  have hn : 0 ≤ k^2 * L := by positivity
  have h₁ := mul_le_mul_of_nonneg_right h hn
  rw [add_mul, he] at h₁
  linarith only [hn,h₁]

theorem windows_success (h : Input I o s T L k g) (hw : ManyWindows I o s L k g) :
    Success I o s L k g := by
  obtain ⟨t, ht, hm, hsmall, hga, herr, hp⟩ := hw
  have hk : 0 < k := by linarith [h.large,h.lower]
  have hL : 0 < L := by linarith [h.growth]
  have hD : 0 ≤ diameter L g := by unfold diameter u; positivity
  have hb := easy_batch I o h.distinct h.clients hm (show 0 < 1/k by positivity)
    hD ht (fun v hv => (h.band v hv).2) hsmall hga herr
  by_contra no
  apply (not_le.mpr hp)
  refine le_trans ((law I).mono ?_) hb
  intro w hw ha
  obtain ⟨wins,inside,pack,count,short,back⟩ := hw
  obtain ⟨l,nd,sub,number,cost⟩ := ha wins inside pack count short back
  exact no ⟨l, sub, nd, number, window_price hL hk cost⟩

theorem batch_of_geometry : Geometry → BatchLemma := by
  rintro ⟨L₀, H⟩
  refine ⟨L₀, ?_⟩
  intro I o s T L k g hl h
  exact (H I o s T L k g hl h).elim (restored_success h) (windows_success h)

end Gap.Target
end
