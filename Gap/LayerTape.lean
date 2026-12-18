import Gap.Action
import Gap.SparseReset
import Gap.Service

/-!
# From chosen cells to restored paths on a region

Use the given action in each selected cell. All other cells, including every
change cell, carry the identity with empty service. Disjoint cell domains
let the layers share their boundary labels without duplicating customers.
-/
noncomputable section
namespace Gap.Target
open scoped Classical

variable {V : Type} {D : Directed V ℝ} {τ : ℝ} {N g r : ℕ}
  {X : Fin r → ℕ → List V} {H : ℕ → V → Prop} {filler : Fin r → V}

private def idle (r : ℕ) : Reset.Step (Fin r) :=
  ⟨Equiv.refl _, fun _ => 0, fun _ => le_rfl⟩

private theorem idle_layer (A : TrackRegion D τ N g X H filler) {j : ℕ} (hj : j < N) :
    Realize.Layer D ((N:ℝ)^2*τ) (H j) (idle r) (A.Z j) (A.Z (j+1)) (fun _ => []) := by
  have cheap (i : Fin r) : Segments.Cheap D ((N:ℝ)^2*τ) (A.Z j i) ⟨A.Z (j+1) i, []⟩ := by
    apply Segments.short_walk (A.reg.pos.trans A.reg.scale)
    have step : D.d (A.Z j i) (A.Z (j+1) i) ≤ τ + (N:ℝ)^2*τ :=
      A.reg.step_cost hj (Or.inl rfl)
    change D.d (A.Z j i) (A.Z (j+1) i) ≤ 4 * ((N:ℝ)^2*τ)
    linarith only [step, A.reg.pos, A.reg.scale]
  exact ⟨by constructor <;> simp, by simp [idle], cheap, cheap⟩

/-- Join the single-cell certificates. At a given cell the ambient pool
may omit already designated customers, but it must still contain every
customer of this and all later cells. -/
theorem local_tape (A : TrackRegion D τ N g X H filler) (t : ℕ → Reset.Step (Fin r))
    (disjoint : ∀ j < N, ∀ k < N, ∀ v, H j v → H k v → j = k)
    (layers : ∀ j < N, ∃ jobs, Realize.Layer D ((N:ℝ)^2*τ) (H j) (t j)
      (A.Z j) (A.Z (j+1)) jobs) :
    Realize.Local D ((N:ℝ)^2*τ) (fun v => ∃ j < N, H j v)
      ((List.range N).map t) (A.Z 0) (A.Z N) := by
  have suffix (k a : ℕ) (eq : a+k = N) (pool : V → Prop)
      (free : ∀ j, a ≤ j → j < N → ∀ v, H j v → pool v) :
      Realize.Local D ((N:ℝ)^2*τ) pool ((List.range' a k).map t) (A.Z a) (A.Z N) := by
    induction k generalizing a pool with
    | zero =>
      have ha : a = N := by omega
      subst a
      exact .nil
    | succ k ih =>
      have ha : a < N := by omega
      obtain ⟨jobs, layer⟩ := layers a ha
      have head : Realize.Layer D ((N:ℝ)^2*τ) pool (t a) (A.Z a) (A.Z (a+1)) jobs :=
        ⟨⟨fun i v h => free a le_rfl ha v (layer.assigned.inside i v h),
          layer.assigned.nodup, layer.assigned.unique⟩, layer.weight, layer.stay, layer.serve⟩
      rw [List.range'_succ, List.map_cons]
      refine .cons head (ih (a+1) (by omega) _ ?_)
      intro j aj hj v hv
      refine ⟨free j (by omega) hj v hv, ?_⟩
      intro i mem
      have self := disjoint a ha j hj v (layer.assigned.inside i v mem) hv
      omega
  rw [List.range_eq_range']
  exact suffix N 0 (by omega) _ (fun j _ hj v hv => ⟨j, hj, hv⟩)

private theorem tape_total (t : ℕ → Reset.Step (Fin r)) (n : ℕ) :
    Reset.total Finset.univ ((List.range n).map t) =
      ∑ j ∈ Finset.range n, ∑ i, (t j).w i := by
  induction n with
  | zero => simp [Reset.total]
  | succ n ih =>
    rw [List.range_succ, List.map_append, Reset.total_append, ih, Finset.sum_range_succ]
    simp [Reset.total]

/-- Each selected stable cell supplies 10Ng service opportunities. One global
joint assignment restores the original endpoints, with the loss controlled by
the change count and the exponential bound on the small classes. -/
theorem layer_tape (A : TrackRegion D τ N g X H filler) (Q : ℕ) {P R : ℝ}
    (hq : r ≤ Q) (hq1 : 1 ≤ Q) (hP : 1 ≤ P) (hR : 0 ≤ R)
    (small : ∀ q : ℕ, (q : ℝ) ≤ 1+4/R → (10:ℝ)^q ≤ P) (hg : 0 < g)
    (disjoint : ∀ j < N, ∀ k < N, ∀ v, H j v → H k v → j = k)
    (pick : Finset ℕ) (sub : pick ⊆ Finset.range N)
    (stable : ∀ j ∈ pick, Tracks.Stable (Tracks.steps A.cells) N j)
    (active : ∀ j ∈ pick, ActiveLayer A R j) :
    ∃ paths : Fin r → List (Segments.Step V),
      (∀ i, Segments.Steps D ((N:ℝ)^2*τ) (A.Z 0 i) (paths i) (A.Z N i)) ∧
      (∀ i, (paths i).length ≤ N) ∧
      Realize.Assigned (fun v => ∃ j < N, H j v) (fun i => Segments.selected (paths i)) ∧
      let y := ∑ i, ((Segments.selected (paths i)).length:ℝ)
      (pick.card:ℝ)*(10*N*g)/2 - (2*(Q:ℝ)^2+1)*Q*P*(10*N*g) ≤ y ∧
      y ≤ (pick.card:ℝ)*(10*N*g) := by
  let B : ℝ := 10*(N:ℝ)*g
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Nat.cast_pos.mpr hg).le
  have choose (j : ℕ) : ∃ a : Reset.Step (Fin r), j < N →
      (∃ jobs, Realize.Layer D ((N:ℝ)^2*τ) (H j) a (A.Z j) (A.Z (j+1)) jobs) ∧
      (∑ i, a.w i) = (if j ∈ pick then B else 0) ∧
      (∀ i, cls A j i (a.p i)) ∧ (∀ i, Large A R j i → a.p i = i) := by
    by_cases sel : j ∈ pick
    · obtain ⟨a, jobs, act, val, same, fixed⟩ := active j sel
      exact ⟨a, fun _ => ⟨⟨jobs, act⟩, val.trans (if_pos sel).symm, same, fixed⟩⟩
    · refine ⟨idle r, fun hj => ⟨⟨_, idle_layer A hj⟩, ?_, ?_, fun _ _ => rfl⟩⟩
      · simp [idle, sel]
      · exact fun _ => ⟨rfl, rfl⟩
  let t := fun j => Classical.choose (choose j)
  have spec := fun j => Classical.choose_spec (choose j)
  have val (j) (hj : j < N) : (∑ i, (t j).w i) = if j ∈ pick then B else 0 :=
    (spec j hj).2.1
  have cap (j) (hj : j < N) : (∑ i, (t j).w i) ≤ B := by
    rw [val j hj]
    split
    · exact le_rfl
    · exact hB
  have zero (j) (hj : j < N) (change : ¬ Tracks.Stable (Tracks.steps A.cells) N j) :
      (∑ i, (t j).w i) = 0 := by
    rw [val j hj, if_neg (fun e => change (stable j e))]
  have total : Reset.total Finset.univ ((List.range N).map t) = (pick.card:ℝ)*B := by
    rw [tape_total]
    have eq : (∑ j ∈ Finset.range N, ∑ i, (t j).w i) =
        ∑ j ∈ Finset.range N, if j ∈ pick then B else 0 :=
      Finset.sum_congr rfl (fun j hj => val j (Finset.mem_range.mp hj))
    rw [eq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub,
      Finset.sum_const, nsmul_eq_mul]
  obtain ⟨reward, joint, lower⟩ := SparseReset.restore A.cells N Q t
    (by simpa using hq) hq1 hB hP hR cap small
    (fun j hj _ => (spec j hj).2.2.1) (fun j hj _ => (spec j hj).2.2.2) zero
  have upper := Assembly.walk_upper joint
  have cert := local_tape A t disjoint (fun j hj => (spec j hj).1)
  obtain ⟨paths, steps, len, unique, score⟩ := Realize.realize joint cert
  rw [total] at lower upper
  refine ⟨paths, steps, fun i => ?_, unique, ?_⟩
  · simp [len]
  · exact ⟨lower.trans_eq score.symm, score.trans_le upper⟩

end Gap.Target
