import Gap.Strip
import Gap.Pick
import Gap.LargeClass

/-!
# Constructing the path certificates in each region
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows Gap.Target.Input Gap.Segments
open scoped Classical
variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k t : ℝ}
  {g N B r : ℕ} {b : ℕ → ℕ} {c : Cells I s b N}
  {rs : List (List ℕ)} {X : GridData s r B}

theorem serve_region (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t) (ok : Good h c t w)
    (runs : Runs c o w (mass I.p s) rs) (board : Board c w rs X)
    (a : Fin B) (f : Fin r → Customer s)
    (embed : walk I.D o ((List.finRange r).flatMap fun i =>
      [leftEnd N X i a (f i), rightEnd N X i a (f i)]) o ≤ 4) :
    Nonempty (Strip c L t g X a f) := by
  by_cases good : Short I N t X a
  case neg => exact skip_strip h c a f good
  let H := fun (j : ℕ) (v : Customer s) => v.val ∈ c.cell (a.val*N+j)
  have bound : r * 10 * g ≤ N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    have rle : (r:ℝ) ≤ L^6 := (Nat.cast_le.mpr board.lim).trans_eq (label_eq h)
    linarith only [sc.prefix_size,mul_le_mul_of_nonneg_right rle (Nat.cast_nonneg (α:=ℝ) g)]
  have within : ∀ j < N, ∀ i, ∀ v ∈ X i a j, H j v :=
    fun j hj i v hv => ((board.cover a j hj v).mp ⟨i,hv⟩).1
  have hn := le_trans (by decide : 1 ≤ 4000) sc.large
  obtain ⟨A⟩ := track_region (subD I s) t N g (fun i => X i a) H f sc.pos hn h.positive
    bound good within
  obtain ⟨pick,sub,stable,active,count⟩ := pick_layers h ok runs board a f A
  have disjoint : ∀ j < N, ∀ k < N, ∀ v, H j v → H k v → j = k := by
    intro j _ k _ v hj hk
    exact Nat.add_left_cancel (eq_cell (c:=c) hj hk)
  have pay : 1 ≤ Assembly.dyadic (Nat.log 2 I.vertices.length) := one_le_pow₀ (by norm_num)
  obtain ⟨paths,steps,size,own,prices⟩ := layer_tape A (labels I) board.lim
    (board.nr.trans board.lim) pay h.diameter_pos.le (reset_scale h hl)
    h.positive disjoint pick sub stable active
  refine ⟨⟨fun i => selected (paths i), flagged A (diameter L g),pick.card,
      ?_,?_,?_,?_,own,?_⟩⟩
  · intro j hj i flag
    have emb : walk I.D o ((List.finRange r).flatMap fun i =>
        [(A.Z 0 i).val,(A.Z N i).val]) o ≤ 4 := by
      simp only [A.start,A.finish]
      exact embed
    exact large_class_return A sc h.diameter_pos
      ⟨_,List.nodup_finRange _,List.mem_finRange,emb⟩ hj flag.1 flag.2
  · rw [if_pos good,zero_add]
    exact count
  · exact Nat.cast_le.mpr ((Finset.card_le_card sub).trans_eq (Finset.card_range N))
  · rw [label_eq h] at prices
    exact prices
  · intro i
    have p := project_plan (steps i) (size i)
    rw [A.start, A.finish] at p
    exact p

end Gap.Target
