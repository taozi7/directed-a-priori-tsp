import Gap.Combine
import Gap.Reduction
import Gap.Supremum
import Gap.Relabel

/-!
# The geometric alternative and the main theorem

If every good reference sample admits the packed windows, that event
has probability at least one half. Otherwise select a single good
sample without such windows. Its heavy blocks contain few visits, and
the chronological construction on the remaining runs supplies a plan.
All subsequent service expectations use a fixed list.
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows

/-- Deterministic extraction on the light runs, including the case
of a large class. -/
theorem extraction {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k t : ℝ}
    {g N : ℕ} {b : ℕ → ℕ} {c : Cells I s b N} {rs : List (List ℕ)}
    (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t) (ok : Good h c t w)
    (runs : Runs c o w (mass I.p s) rs) :
    Restored I o s k g ∨ WindowEvent I o s t (diameter L g) w := by
  by_cases hw : WindowEvent I o s t (diameter L g) w
  · exact .inr hw
  · exact .inl (light_construction h hl sc ok runs hw)

/-- The common threshold is independent of the instance and the band. -/
theorem geometry_at (I : Instance ℕ) (o : ℕ) (s : List ℕ) (T L k : ℝ) (g : ℕ)
    (hl : ((819200:ℕ):ℝ) ≤ L) (h : Input I o s T L k g) :
    Restored I o s k g ∨ ManyWindows I o s L k g := by
  push_cast at hl
  obtain ⟨b,ord,bound⟩ := ordered h
  obtain ⟨N,t,sc⟩ := cut_scale_exists h hl
  obtain ⟨c⟩ := cells h b ord sc.large
  obtain ⟨hm,err,ga,_⟩ := regular_scale h hl
  have p := good_probability h hl c sc bound
  by_cases ex : ∃ w, Good h c t w ∧ ¬ WindowEvent I o s t (diameter L g) w
  · obtain ⟨w,good,nowin⟩ := ex
    have few := lt_of_not_ge (fun many => nowin
      (event_of_heavy h ord sc good.regular c.heavy c.heavy_bound many))
    obtain ⟨rs,runs⟩ := light_runs good few
    exact .inl ((extraction h hl sc good runs).resolve_right nowin)
  · push_neg at ex
    have p' : 1/2 ≤ prob I.p I.vertices (WindowEvent I o s t (diameter L g)) :=
      p.trans ((law I).mono ex)
    exact .inr ⟨t,sc.pos.le,by linarith,by linarith,ga,sc.window,by linarith only [p',err]⟩

theorem geometry : Geometry := ⟨819200, geometry_at⟩

theorem batch_at (I : Instance ℕ) (o : ℕ) (s : List ℕ) (T L k : ℝ) (g : ℕ)
    (hl : ((819200:ℕ):ℝ) ≤ L) (h : Input I o s T L k g) :
    Success I o s L k g :=
  (geometry_at I o s T L k g hl h).elim (restored_success h) (windows_success h)

theorem batch : BatchLemma := batch_of_geometry geometry

end Gap.Target

namespace Gap

/-- Logarithmic upper bound with no hypotheses on the geometry beyond
those in the definition of a directed product instance. -/
theorem upper : Model.Upper := Target.upper_of_batch Target.batch

/-- The per-instance upper bound and equal-probability lower witnesses. -/
theorem tight : Model.Tight := ⟨upper, lowerEqual⟩

/-- The two actual suprema, including every sufficiently large size.
The definition of TightGaps uses cubes and the integer binary logarithm. -/
theorem main : Supremum.TightGaps := Supremum.tight tight

/-- Expanded main statement. -/
theorem adaptivity_gap :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      c*n ≤ (Nat.log 2 n:ℝ)*(Supremum.equalGap n)^3 ∧
      (Nat.log 2 n:ℝ)*(Supremum.equalGap n)^3 ≤ (Nat.log 2 n:ℝ)*(Supremum.gap n)^3 ∧
      (Nat.log 2 n:ℝ)*(Supremum.gap n)^3 ≤ C*n := main

/-- All finite vertex types have the same uniform upper bound. -/
theorem upper_all :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (U : Type) [DecidableEq U] (I : Model.Instance U), n₀ ≤ I.vertices.length →
        (Nat.log 2 I.vertices.length:ℝ) * Model.P I ^ 3 ≤
          C * I.vertices.length * Model.B I ^ 3 :=
  Relabel.upper_all main

/-- Explicit witnesses to the asymptotic inequalities. The threshold is
a sufficient one and no optimality of the constants is asserted. -/
theorem finite_bounds (n : ℕ) (hn : 2^819200 ≤ n) :
    (1/(2*16384^3):ℝ)*n ≤ (Nat.log 2 n:ℝ)*(Supremum.equalGap n)^3 ∧
    (Nat.log 2 n:ℝ)*(Supremum.equalGap n)^3 ≤ (Nat.log 2 n:ℝ)*(Supremum.gap n)^3 ∧
    (Nat.log 2 n:ℝ)*(Supremum.gap n)^3 ≤ (6*Target.C₀)^3*8*n := by
  have weaken (b : ℕ) (hb : 14 ≤ b) (hn : 2^b ≤ n) : 16384 ≤ n :=
    le_trans (show 16384 ≤ 2^14 by decide) ((Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans hn)
  have h₀ := weaken 819200 (by decide) hn
  have h₂ : 2 ≤ n := le_trans (by decide) h₀
  obtain ⟨I,hv,he,hb,hlo⟩ := Lower.transfer (@Grid.reindex) n h₀
  refine ⟨Supremum.equal_gap_lower (Nat.cast_nonneg _) I hv he hb hlo,
    Supremum.gap_compare h₂, Supremum.gap_upper h₂ (Nat.cast_nonneg _) ?_⟩
  intro J hj _
  rw [← hj] at hn ⊢
  exact Target.upper_at (by decide : 128 ≤ 819200) Target.batch_at J hn

end Gap
