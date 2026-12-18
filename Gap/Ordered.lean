import Gap.Geometry
import Gap.Partition

/-!
# A fixed ordered partition for a normalized batch

The reference tour is the optimal depot walk through the realized customers
of the batch. The partition uses the entire distribution of that walk, and
is chosen before the sample. The bound is on the same decrease statistic
that controls the number of runs in §6.
-/

namespace Gap.Target

open Gap.Model Gap.Windows

private theorem partition_price {L : ℝ} {g r : ℕ} (big : 128 ≤ L)
    (rle : (r : ℝ) ≤ L + 1) :
    4 * (r : ℝ) * (1 + 2 * r) / diameter L g ≤ L^5 / 16 := by
  have one : 1 ≤ L := by linarith
  have pos : 0 < L := by linarith
  have uone : 1 ≤ u g := by
    unfold u
    rw [Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have upos : 0 < u g := by linarith
  have diam : 0 < diameter L g := by unfold diameter; positivity
  have numerator : 4 * (r : ℝ) * (1 + 2 * r) ≤ 4 * (2 * L) * (5 * L) :=
    mul_le_mul (by linarith only [rle, one]) (by linarith only [rle, one])
      (by positivity) (by positivity)
  apply (div_le_iff₀ diam).mpr
  unfold diameter
  rw [← mul_div_assoc, le_div_iff₀ pos]
  have growth : L^3 ≤ L^5 := pow_le_pow_right₀ one (by decide)
  have low : L^5 ≤ L^5 * u g := le_mul_of_one_le_right (by positivity) uone
  linarith only [mul_le_mul_of_nonneg_right numerator pos.le, growth, low,
    show 0 ≤ L^5 by positivity]

/-- The ordered partition estimate of §5.1 for the concrete product model.
The head and tail of the tour are connected to the depot but those arcs
are excluded from the decrease count. -/
theorem ordered {I : Instance ℕ} {o : ℕ} {s : List ℕ} {T L k : ℝ} {g : ℕ}
    (h : Input I o s T L k g) :
    ∃ b : ℕ → ℕ, Partition.Ordered I.D.d (diameter L g) s.toFinset b ∧
      mean I.p I.vertices (fun w =>
        (Tracks.decreases b 0 (best (onSample w s) (fun l => walk I.D o l o)) : ℝ)) ≤ L^5 / 16 := by
  have hL : 0 < L := by linarith only [h.growth]
  have hT : 0 < T := by linarith only [h.large]
  have hD : 0 < diameter L g := by unfold diameter u; positivity
  have nonempty : s.toFinset.Nonempty := by
    have pos : 0 < mass I.p s := lt_of_lt_of_le (by positivity) h.enough
    cases s with
    | nil => simp [mass] at pos
    | cons x xs => exact ⟨x, List.mem_toFinset.mpr (by simp)⟩
  let tour := fun w => best (onSample w s) (fun l => walk I.D o l o)
  have budget : mean I.p I.vertices (fun w => walk I.D o (tour w) o) ≤ 1 :=
    (reference_mean I o h.distinct h.clients h.depot h.miss h.certain).trans h.normalized.le
  have inside (w : List ℕ) (_ : w.Sublist I.vertices) (v : ℕ) (hv : v ∈ tour w) :
      v ∈ s.toFinset := by
    have mem : v ∈ onSample w s := (best_perm _ _).subset hv
    exact List.mem_toFinset.mpr (List.mem_of_mem_filter mem)
  have outside : o ∉ s.toFinset := fun mem => h.miss (List.mem_toFinset.mp mem)
  obtain ⟨b, ord, est⟩ := Partition.reference_decreases I o I.vertices tour budget hD
    s.toFinset nonempty outside inside
  have sub : s.toFinset ⊆ I.vertices.toFinset :=
    fun _ hv => List.mem_toFinset.mpr (h.clients (List.mem_toFinset.mp hv))
  have nle := (Finset.card_le_card sub).trans I.vertices.toFinset_card_le
  have logle : (Nat.log 2 s.toFinset.card : ℝ) ≤ L := by
    rw [h.log]
    exact Nat.cast_le.mpr (Nat.log_mono_right nle)
  refine ⟨b, ord, est.trans (partition_price h.growth ?_)⟩
  rw [Nat.cast_succ]
  exact add_le_add_right logle _

end Gap.Target
