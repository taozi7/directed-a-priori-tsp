import Gap.CutScale
import Gap.Runs
import Gap.ShortReturn
import Gap.Parameters

/-!
# Heavy blocks

A family of blocks with at most M/N members and at least M/8 visits
already forces the packed-window event. Only the remaining case needs
the local networks.
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows
variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k t : ℝ} {g N : ℕ} {b : ℕ → ℕ}

/-- The two types of discarded visits, partial windows and long windows,
fit in the numerical slack required by the packing lemma. -/
theorem segment_slack {M : ℝ} {n : ℕ} (sc : CutScale n L M k g N t)
    (hl : 1 ≤ L) {r : ℕ} (few : (r:ℝ)*N ≤ 2*(L^6)*M) :
    99 * (r:ℝ) + 100*(4/t) ≤ M/20 := by
  have hL : 1 ≤ L^6 := one_le_pow₀ hl
  have hn : (4000:ℝ) ≤ N := by exact_mod_cast sc.large
  have np : (0:ℝ) < N := by linarith
  have hp : 0 < t := sc.pos
  have hw : 0 ≤ M := nonneg_of_mul_nonneg_left
    ((show (0:ℝ) ≤ 100000 * (N:ℝ)^2 by positivity).trans sc.discard) hp
  have bound₁ : 50000 * (r:ℝ) ≤ M := by
    apply le_of_mul_le_mul_right _ (show 0 < L^6 by linarith)
    have h := mul_le_mul_of_nonneg_left sc.changes (Nat.cast_nonneg (α:=ℝ) r)
    have h' := mul_le_mul_of_nonneg_left (show L^6 ≤ (L^6)^2 by nlinarith)
      (Nat.cast_nonneg (α:=ℝ) r)
    linarith only [h,h',few]
  have bound₂ : 100*(4/t) ≤ M/100 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    nlinarith only [sc.discard, show (1:ℝ) ≤ (N:ℝ)^2 by nlinarith]
  linarith only [bound₁,bound₂,hw,Nat.cast_nonneg (α:=ℝ) r]

def heavyVisits (b : ℕ → ℕ) (A : Finset ℕ) (r : List ℕ) :=
  r.filter fun v => decide (b v ∈ A)

theorem event_of_heavy (h : Input I o s T L k g)
    (ord : Partition.Ordered I.D.d (diameter L g) s.toFinset b)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t)
    (reg : Regular I o s L b w)
    (A : Finset ℕ) (few : (A.card:ℝ)*N ≤ mass I.p s)
    (many : mass I.p s / 8 ≤ (heavyVisits b A (tour I o s w)).length) :
    WindowEvent I o s t (diameter L g) w := by
  obtain ⟨seg,sub,eq,cap,hom⟩ := heavy_segments b (tour I o s w) A
  unfold heavyVisits at many
  rw [eq] at many
  have one : 1 ≤ L := by linarith [h.growth]
  have hn : 1 ≤ L^6 := one_le_pow₀ one
  have hs : (seg.length:ℝ)*N ≤ 2*(L^6)*mass I.p s := by
    have ub : (seg.length:ℝ) ≤
        ((Tracks.decreases b 0 (tour I o s w):ℝ)+1) * A.card := by exact_mod_cast cap
    have h₁ := mul_le_mul_of_nonneg_right
      (show (Tracks.decreases b 0 (tour I o s w):ℝ)+1 ≤ 2*(L^6) by
        linarith only [reg.2.2.2.2,hn,pow_le_pow_right₀ one (by decide : (5:ℕ) ≤ 6)])
      (Nat.cast_nonneg (α:=ℝ) A.card)
    refine (mul_le_mul_of_nonneg_right (ub.trans h₁) (Nat.cast_nonneg N)).trans ?_
    rw [mul_assoc _ (A.card:ℝ)]
    exact mul_le_mul_of_nonneg_left few (by linarith)
  refine event_of_segments h reg sc.pos sub
    (by linarith only [many, mass_nonneg I.pos s]) (segment_slack sc one hs) ?_
  intro l hl x hx y hy
  have sub' : l ⊆ s := fun _ hz =>
    (tour_inside I o s w).1 (sub.subset (List.mem_flatten.mpr ⟨l,hl,hz⟩))
  have d := (ord y (List.mem_toFinset.mpr (sub' hy))).2 x
    (List.mem_toFinset.mpr (sub' hx)) (hom l hl y hy x hx)
  linarith only [d,h.diameter_pos]

end Gap.Target
