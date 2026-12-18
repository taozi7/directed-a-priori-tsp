import Gap.Model
import Mathlib.Tactic.Positivity
import Gap.Tracks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold

/-!
# A finite deterministic proof of the ordered partition bound in §5.1

An edge has nonnegative weight and two endpoint radii `x, y`. Only the
direction crossing from `x ≤ t` to `t < y` is charged. No integration or
sampling from an exponential distribution is needed. We minimize a
piecewise-linear potential over a finite set of exit radii.
-/

namespace Gap.Partition

open Finset

variable {E V : Type} [Fintype E]

noncomputable def cut (w x y : E → ℝ) (t : ℝ) :=
  ∑ e, if x e ≤ t ∧ t < y e then w e else 0

private noncomputable def remaining (w x y : E → ℝ) (t : ℝ) :=
  ∑ e, w e * max 0 (y e - max t (x e))

/-- A weighted averaging inequality for an arbitrary finite family of intervals.
Edges starting beyond the interval should be given zero weight. -/
theorem threshold (w x y : E → ℝ) (nw : ∀ e, 0 ≤ w e)
    {a b K : ℝ} (ab : a < b)
    (budget : (∑ e, w e * max 0 (y e - x e)) ≤ K * (b - a)) :
    ∃ t, a ≤ t ∧ t < b ∧ cut w x y t ≤ K := by
  classical
  let S := insert a ((univ.image y).filter fun t => a ≤ t ∧ t < b)
  let P := fun t => remaining w x y t + K * t
  have start : a ∈ S := mem_insert_self _ _
  have first : P a ≤ P b := by
    have h : remaining w x y a ≤ ∑ e, w e * max 0 (y e - x e) := by
      apply sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left (max_le_max (le_refl _)
        (sub_le_sub_left (le_max_right a (x e)) _)) (nw e)
    have endpt : 0 ≤ remaining w x y b :=
      sum_nonneg fun e _ => mul_nonneg (nw e) (le_max_left _ _)
    unfold P
    linarith only [h, budget, endpt]
  obtain ⟨t, ht, opt⟩ := exists_min_image S P ⟨a, start⟩
  have bounds : a ≤ t ∧ t < b := by
    rcases mem_insert.mp ht with rfl | h
    · exact ⟨le_rfl, ab⟩
    · exact (mem_filter.mp h).2
  let T := insert b ((univ.image y).filter fun u => t < u ∧ u < b)
  obtain ⟨z, hz, zmin⟩ := exists_min_image T id ⟨b, mem_insert_self _ _⟩
  have good : t < z ∧ P t ≤ P z := by
    rcases mem_insert.mp hz with rfl | h
    · exact ⟨bounds.2, (opt _ start).trans first⟩
    · obtain ⟨h₁, h₂, h₃⟩ := mem_filter.mp h
      exact ⟨h₂, opt z (mem_insert_of_mem (mem_filter.mpr
        ⟨h₁, bounds.1.trans h₂.le, h₃⟩))⟩
  have cap (e : E) (he : t < y e) : z ≤ y e := by
    by_cases h : y e < b
    · exact zmin _ (mem_insert_of_mem (mem_filter.mpr
        ⟨mem_image_of_mem _ (mem_univ e), he, h⟩))
    · exact (show z ≤ b from zmin b (mem_insert_self _ _)).trans (le_of_not_gt h)
  have decay : (z - t) * cut w x y t ≤ remaining w x y t - remaining w x y z := by
    unfold cut remaining
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro e _
    split
    next he =>
      have near := he.1
      have far := cap e he.2
      rw [max_eq_left near, max_eq_left (near.trans good.1.le),
        max_eq_right (sub_nonneg.mpr he.2.le), max_eq_right (sub_nonneg.mpr far)]
      exact le_of_eq (by ring)
    next =>
      rw [mul_zero]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (max_le_max (le_refl _)
        (sub_le_sub_left (max_le_max good.1.le le_rfl) _)) (nw e))
  refine ⟨t, bounds.1, bounds.2, le_of_mul_le_mul_left ?_ (sub_pos.mpr good.1)⟩
  have opt' := good.2
  unfold P at opt'
  linarith only [decay, opt']

/-- One of the equal-width annuli has at most twofold growth after adding
a seed. The seed is charged once per split. -/
theorem doubling (f : Nat → ℝ) (k : Nat) (kp : 0 < k) (size : f k ≤ 2^k * f 0) :
    ∃ i, i < k ∧ f (i+1) ≤ 2 * f i := by
  by_contra none
  have grow (i : Nat) (hi : i < k) : 2 * f i < f (i+1) :=
    lt_of_not_ge (fun h => none ⟨i, hi, h⟩)
  have strict (j : Nat) (hj : j < k) : 2^(j+1) * f 0 < f (j+1) := by
    induction j with
    | zero => simpa using grow 0 hj
    | succ j ih =>
      rw [pow_succ]
      linarith only [ih (Nat.lt_of_succ_lt hj), grow (j+1) hj]
  cases k with
  | zero => contradiction
  | succ k => exact (not_lt_of_ge size) (strict k (Nat.lt_succ_self k))


variable [DecidableEq V]

noncomputable def load (q : E → ℝ) (X : E → V) (U : Finset V) :=
  ∑ e, if X e ∈ U then q e else 0

noncomputable def cross (w : E → ℝ) (X Y : E → V) (H B : Finset V) :=
  ∑ e, if X e ∈ H ∧ Y e ∈ B then w e else 0

noncomputable def ball (U : Finset V) (r : V → ℝ) (t : ℝ) := U.filter (fun v => r v ≤ t)

theorem load_mono {q : E → ℝ} (nq : ∀ e, 0 ≤ q e) (X : E → V) {A B : Finset V}
    (h : A ⊆ B) : load q X A ≤ load q X B := by
  apply sum_le_sum
  intro e _
  by_cases ha : X e ∈ A
  · simp [ha, h ha]
  · simp [ha]; split <;> simp [nq]

theorem load_nonneg {q : E → ℝ} (nq : ∀ e, 0 ≤ q e) (X : E → V) (U : Finset V) :
    0 ≤ load q X U :=
  sum_nonneg fun e _ => by split <;> simp [nq]

variable {k : Nat} {W seed : ℝ} {w q : E → ℝ}

/-- One small cut. The radius function can be an out-distance or in-distance,
with endpoints interchanged in the second case. `q e` is the weighted length. -/
theorem ball_cut (X Y : E → V) (U : Finset V) (r : V → ℝ)
    (nw : ∀ e, 0 ≤ w e) (nq : ∀ e, 0 ≤ q e)
    (dist : ∀ e, w e * (r (Y e) - r (X e)) ≤ q e)
    (kp : 0 < k) (wp : 0 < W) (total : seed + (∑ e, q e) ≤ 2^k * seed) :
    ∃ t, 0 ≤ t ∧ t ≤ k * W ∧
      W * cross w X Y (ball U r t) (U \ ball U r t) ≤
        2 * (seed + load q X (ball U r t)) := by
  let f := fun i : Nat => seed + load q X (ball U r (i * W))
  have full : f k ≤ seed + ∑ e, q e := by
    apply add_le_add_left
    apply sum_le_sum
    intro e _
    split <;> simp [nq]
  have init : seed ≤ f 0 := le_add_of_nonneg_right (load_nonneg nq _ _)
  have top := (full.trans total).trans (mul_le_mul_of_nonneg_left init (by positivity))
  obtain ⟨i, hi, low⟩ := doubling f k kp top
  let a := (i : ℝ) * W
  let b := ((i+1 : Nat) : ℝ) * W
  have span : b - a = W := by unfold a b; rw [Nat.cast_succ]; ring
  have ab : a < b := sub_pos.mp (span.symm ▸ wp)
  let w' := fun e => if X e ∈ ball U r b ∧ Y e ∈ U then w e else 0
  have nn (e : E) : 0 ≤ w' e := by unfold w'; split <;> simp [nw]
  have localBound : (∑ e, w' e * max 0 (r (Y e) - r (X e))) ≤ load q X (ball U r b) := by
    apply sum_le_sum
    intro e _
    unfold w'
    split
    next h =>
      rw [if_pos h.1]
      rcases le_total 0 (r (Y e) - r (X e)) with pos | neg
      · rw [max_eq_right pos]; exact dist e
      · rw [max_eq_left neg, mul_zero]; exact nq e
    next => rw [zero_mul]; split <;> simp [nq]
  have seednn : 0 ≤ seed := by
    have factor : (1 : ℝ) < 2^k := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt kp)
    have ss : seed ≤ 2^k * seed := (le_add_of_nonneg_right (sum_nonneg (fun e _ => nq e))).trans total
    by_contra h
    linarith only [mul_lt_mul_of_neg_right factor (lt_of_not_ge h), ss]
  have bound : (∑ e, w' e * max 0 (r (Y e) - r (X e))) ≤
      (2 * f i / W) * (b-a) := by
    rw [span, div_mul_cancel₀ _ wp.ne']
    exact localBound.trans ((le_add_of_nonneg_left seednn).trans low)
  obtain ⟨t, ta, tb, small⟩ := threshold w' (fun e => r (X e)) (fun e => r (Y e)) nn ab bound
  have edge : cross w X Y (ball U r t) (U \ ball U r t) ≤
      cut w' (fun e => r (X e)) (fun e => r (Y e)) t := by
    apply sum_le_sum
    intro e _
    split
    next h =>
      obtain ⟨hx, hy⟩ := h
      obtain ⟨hu, le⟩ := mem_filter.mp hx
      obtain ⟨hv, ny⟩ := mem_sdiff.mp hy
      have gt : t < r (Y e) := lt_of_not_ge (fun z => ny (mem_filter.mpr ⟨hv, z⟩))
      rw [if_pos ⟨le, gt⟩]
      exact le_of_eq (if_pos (show X e ∈ ball U r b ∧ Y e ∈ U from
        ⟨mem_filter.mpr ⟨hu, le.trans tb.le⟩, hv⟩)).symm
    next => split <;> simp [nn]
  have sub : ball U r a ⊆ ball U r t :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans ta⟩
  have increasing : f i ≤ seed + load q X (ball U r t) :=
    add_le_add_left (load_mono nq X sub) _
  have endpt : b ≤ (k : ℝ) * W := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) wp.le
  refine ⟨t, (mul_nonneg (Nat.cast_nonneg i) wp.le).trans ta, tb.le.trans endpt, ?_⟩
  have est := (le_div_iff₀ wp).mp (edge.trans small)
  linarith only [est, increasing]


noncomputable def volume (q : E → ℝ) (X Y : E → V) (S : Finset V) :=
  load q X S + load q Y S

def GoodSplit (w q : E → ℝ) (X Y : E → V) (U H : Finset V) (W seed : ℝ) :=
  H ⊆ U ∧ H.Nonempty ∧ 2*H.card ≤ U.card ∧
    (W * cross w X Y H (U \ H) ≤ 2 * (seed + volume q X Y H) ∨
     W * cross w Y X H (U \ H) ≤ 2 * (seed + volume q X Y H))

/-- Out-ball and in-ball at a far pair are disjoint. Grow the smaller one,
using the directed triangle inequality with the corresponding orientation. -/
theorem small_split (X Y : E → V) (U : Finset V) {d : V → V → ℝ}
    (md : Tracks.Metric d) (nw : ∀ e, 0 ≤ w e)
    (cost : ∀ e, q e = w e * d (X e) (Y e))
    (kp : 0 < k) (wp : 0 < W) (total : seed + (∑ e, q e) ≤ 2^k * seed)
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) (far : 2 * (k : ℝ) * W < d x y) :
    ∃ H, GoodSplit w q X Y U H W seed := by
  have nq (e : E) : 0 ≤ q e := by rw [cost]; exact mul_nonneg (nw e) (md.nonneg _ _)
  let out := fun z => d x z
  let inn := fun z => d z y
  let L := (k : ℝ) * W
  have dj : Disjoint (ball U out L) (ball U inn L) := by
    apply disjoint_left.mpr
    intro z h₁ h₂
    have one : d x z ≤ (k : ℝ) * W := (mem_filter.mp h₁).2
    have two : d z y ≤ (k : ℝ) * W := (mem_filter.mp h₂).2
    linarith only [one, two, md.triangle x z y, far]
  have count : (ball U out L).card + (ball U inn L).card ≤ U.card := by
    rw [← card_union_of_disjoint dj]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have half (r : V → ℝ) (t : ℝ) (le : t ≤ L) :
      (ball U r t).card ≤ (ball U r L).card :=
    card_le_card fun z h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans le⟩
  by_cases small : 2*(ball U out L).card ≤ U.card
  · have dist (e : E) : w e * (out (Y e) - out (X e)) ≤ q e := by
      rw [cost]
      apply mul_le_mul_of_nonneg_left _ (nw e)
      unfold out
      linarith only [md.triangle x (X e) (Y e)]
    obtain ⟨t, pos, le, cutCost⟩ := ball_cut X Y U out nw nq dist kp wp total
    have h := half out t le
    refine ⟨ball U out t, filter_subset _ _, ⟨x, mem_filter.mpr ⟨hx, ?_⟩⟩, by omega, Or.inl ?_⟩
    · simpa [out, md.diag] using pos
    · unfold volume
      linarith only [cutCost, load_nonneg nq Y (ball U out t)]
  · have dist (e : E) : w e * (inn (X e) - inn (Y e)) ≤ q e := by
      rw [cost]
      apply mul_le_mul_of_nonneg_left _ (nw e)
      unfold inn
      linarith only [md.triangle (X e) (Y e) y]
    obtain ⟨t, pos, le, cutCost⟩ := ball_cut Y X U inn nw nq dist kp wp total
    have h := half inn t le
    refine ⟨ball U inn t, filter_subset _ _, ⟨y, mem_filter.mpr ⟨hy, ?_⟩⟩, by omega, Or.inr ?_⟩
    · simpa [inn, md.diag] using pos
    · unfold volume
      linarith only [cutCost, load_nonneg nq X (ball U inn t)]

private theorem load_split (q : E → ℝ) (X : E → V) {U H : Finset V} (sub : H ⊆ U) :
    load q X H + load q X (U \ H) = load q X U := by
  unfold load
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : X e ∈ H
  · simp [h, sub h]
  · simp [h]

theorem volume_split (q : E → ℝ) (X Y : E → V) {U H : Finset V} (sub : H ⊆ U) :
    volume q X Y H + volume q X Y (U \ H) = volume q X Y U := by
  unfold volume
  linarith only [load_split q X sub, load_split q Y sub]


/-- Equal ranks are blocks, ordered by rank. Missing rank values can be skipped. -/
def Ordered (d : V → V → ℝ) (D : ℝ) (S : Finset V) (p : V → Nat) : Prop :=
  ∀ x ∈ S, p x < S.card ∧ ∀ y ∈ S, p x = p y → d x y ≤ D

noncomputable def backward (w : E → ℝ) (X Y : E → V) (U : Finset V) (p : V → Nat) :=
  ∑ e, if X e ∈ U ∧ Y e ∈ U ∧ p (Y e) < p (X e) then w e else 0

variable {d : V → V → ℝ} {D : ℝ} {A B U : Finset V} {p r : V → Nat}

/-- Concatenate two orders. A crossing arc is backward exactly when its
tail is on the right and its head on the left. -/
theorem join_orders (w : E → ℝ) (X Y : E → V)
    (dj : Disjoint A B) (eq : A ∪ B = U) (pa : Ordered d D A p) (pb : Ordered d D B r) :
    ∃ h, Ordered d D U h ∧
      backward w X Y U h = backward w X Y A p + backward w X Y B r + cross w X Y B A := by
  subst U
  let h := fun x => if x ∈ A then p x else A.card + r x
  have left (x : V) (hx : x ∈ A) : h x = p x := if_pos hx
  have right (x : V) (hx : x ∈ B) : h x = A.card + r x :=
    if_neg (disjoint_left.mp dj.symm hx)
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    rw [card_union_of_disjoint dj]
    rcases mem_union.mp hx with ha | hb
    · rw [left _ ha]
      have lt := (pa x ha).1
      refine ⟨by omega, ?_⟩
      intro y hy e
      rcases mem_union.mp hy with ya | yb
      · rw [left _ ya] at e
        exact (pa _ ha).2 _ ya e
      · rw [right _ yb] at e
        omega
    · rw [right _ hb]
      have lt := (pb x hb).1
      refine ⟨by omega, ?_⟩
      intro y hy e
      rcases mem_union.mp hy with ya | yb
      · rw [left _ ya] at e
        have := (pa _ ya).1
        omega
      · rw [right _ yb] at e
        exact (pb _ hb).2 _ yb (Nat.add_left_cancel e)
  · unfold backward cross
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases xa : X e ∈ A
    · have xb := disjoint_left.mp dj xa
      by_cases ya : Y e ∈ A
      · simp [xa, xb, ya, left _ xa, left _ ya]
      · by_cases yb : Y e ∈ B
        · have lt : ¬ A.card + r (Y e) < p (X e) :=
            Nat.not_lt.mpr (Nat.le_trans (pa _ xa).1.le (Nat.le_add_right _ _))
          simp [xa, xb, ya, yb, left _ xa, right _ yb, lt]
        · simp [xa, xb, ya, yb]
    · by_cases xb : X e ∈ B
      · by_cases ya : Y e ∈ A
        · have yb := disjoint_left.mp dj ya
          have lt : p (Y e) < A.card + r (X e) :=
            Nat.lt_of_lt_of_le (pa _ ya).1 (Nat.le_add_right _ _)
          simp [xa, xb, ya, yb, right _ xb, left _ ya, lt]
        · by_cases yb : Y e ∈ B
          · simp [xa, xb, ya, yb, right _ xb, right _ yb]
          · simp [xa, xb, ya, yb]
      · simp [xa, xb]

theorem GoodSplit.join {X Y : E → V} {H : Finset V}
    (g : GoodSplit w q X Y U H W seed) (pa : Ordered d D H p) (pb : Ordered d D (U \ H) r) :
    ∃ h, Ordered d D U h ∧ W * backward w X Y U h ≤
      W * backward w X Y H p + W * backward w X Y (U \ H) r +
      2 * (seed + volume q X Y H) := by
  rcases g.2.2.2 with out | inn
  · obtain ⟨h, ord, eq⟩ := join_orders w X Y sdiff_disjoint (sdiff_union_of_subset g.1) pb pa
    refine ⟨h, ord, ?_⟩
    rw [eq]
    linarith only [out]
  · obtain ⟨h, ord, eq⟩ := join_orders w X Y disjoint_sdiff (union_sdiff_of_subset g.1) pa pb
    have swap : cross w X Y (U \ H) H = cross w Y X H (U \ H) := by
      unfold cross
      apply sum_congr rfl
      intro e _
      simp only [and_comm]
    refine ⟨h, ord, ?_⟩
    rw [eq, swap]
    linarith only [inn]


/-- Charge a split to the small side only. Each endpoint can be charged at
most `l` times when the initial set has at most `2^l` vertices. The additive
seed is charged at most `card U - 1` times, once per internal node. -/
theorem ordered_partition (X Y : E → V) (md : Tracks.Metric d) (nw : ∀ e, 0 ≤ w e)
    (cost : ∀ e, q e = w e * d (X e) (Y e))
    (kp : 0 < k) (wp : 0 < W) (sn : 0 ≤ seed) (total : seed + (∑ e, q e) ≤ 2^k * seed)
    (U : Finset V) (ne : U.Nonempty) (l : Nat) (size : U.card ≤ 2^l) :
    ∃ h, Ordered d (2 * (k : ℝ) * W) U h ∧
      W * backward w X Y U h ≤ 2 * ((U.card - 1 : ℝ) * seed + l * volume q X Y U) := by
  induction U using Finset.strongInductionOn generalizing l with
  | _ U ih =>
    by_cases far : ∃ x ∈ U, ∃ y ∈ U, 2 * (k : ℝ) * W < d x y
    · obtain ⟨x, hx, y, hy, gt⟩ := far
      obtain ⟨H, g⟩ := small_split X Y U md nw cost kp wp total hx hy gt
      have Hpos := g.2.1.card_pos
      have half := g.2.2.1
      have en := card_sdiff_add_card_eq_card g.1
      have less : H ⊂ U := ⟨g.1, fun h => by have := card_le_card h; omega⟩
      have rem : U \ H ⊂ U :=
        ⟨sdiff_subset, fun h => by have := card_le_card h; omega⟩
      have rne : (U \ H).Nonempty := card_pos.mp (by omega)
      cases l with
      | zero => simp only [pow_zero] at size; omega
      | succ l =>
        have small : H.card ≤ 2^l := by rw [pow_succ] at size; omega
        obtain ⟨p, ordH, costH⟩ := ih H less g.2.1 l small
        obtain ⟨r, ordR, costR⟩ := ih (U \ H) rem rne (l+1)
          ((card_le_card sdiff_subset).trans size)
        obtain ⟨h, ord, join⟩ := g.join ordH ordR
        refine ⟨h, ord, ?_⟩
        have count : ((U \ H).card : ℝ) + H.card = U.card := by
          rw [← Nat.cast_add, en]
        rw [Nat.cast_succ] at costR ⊢
        rw [← volume_split q X Y g.1, ← count]
        linarith only [costH, costR, join]
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · exact fun x hx => ⟨ne.card_pos, fun y hy _ => le_of_not_gt (fun h => far ⟨x, hx, y, hy, h⟩)⟩
      · have nq (e : E) : 0 ≤ q e := by rw [cost]; exact mul_nonneg (nw e) (md.nonneg _ _)
        have v : 0 ≤ volume q X Y U := add_nonneg (load_nonneg nq _ _) (load_nonneg nq _ _)
        have n : (1 : ℝ) ≤ U.card := by
          simpa using (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ U.card from ne.card_pos)
        have nn := mul_nonneg (sub_nonneg.mpr n) sn
        simp only [backward, lt_self_iff_false, and_false, if_false, sum_const_zero, mul_zero]
        exact mul_nonneg (by norm_num) (add_nonneg nn (mul_nonneg (Nat.cast_nonneg _) v))


/-- Deterministic finite form of the ordered partition lemma. A list of
arcs with arbitrary nonnegative weights is allowed, including repetitions.
For `k` the least integer with `card U < 2^k`, the coefficient is
`O(log²(card U)/D)`. Taking expected traversal counts for the weights
fixes one order before the reference sample is drawn. -/
theorem weighted_partition (X Y : E → V) (md : Tracks.Metric d)
    (nw : ∀ e, 0 ≤ w e) (Dpos : 0 < D) (U : Finset V)
    (ne : U.Nonempty) (size : U.card < 2^k) :
    ∃ h, Ordered d D U h ∧
      backward w X Y U h ≤
        4 * (k : ℝ) * (1 + 2 * k) * (∑ e, w e * d (X e) (Y e)) / D := by
  let q := fun e => w e * d (X e) (Y e)
  let T := ∑ e, q e
  have nq (e : E) : 0 ≤ q e := mul_nonneg (nw e) (md.nonneg _ _)
  have Tn : 0 ≤ T := sum_nonneg fun e _ => nq e
  have np : 0 < (U.card : ℝ) := Nat.cast_pos.mpr ne.card_pos
  have kp : 0 < k := by
    have n := ne.card_pos
    by_contra fail
    have z : k = 0 := by omega
    rw [z, pow_zero] at size
    omega
  have kr : (0 : ℝ) < k := Nat.cast_pos.mpr kp
  let W := D / (2 * (k : ℝ))
  let seed := T / U.card
  have sn : 0 ≤ seed := div_nonneg Tn np.le
  have ns : (U.card : ℝ) * seed = T := mul_div_cancel₀ _ np.ne'
  have sz : (U.card : ℝ) + 1 ≤ 2^k := by
    have z : ((U.card + 1 : Nat) : ℝ) ≤ ((2^k : Nat) : ℝ) := Nat.cast_le.mpr size
    simpa using z
  have total : seed + T ≤ 2^k * seed := by
    linarith only [mul_le_mul_of_nonneg_right sz sn, ns]
  have den : 0 < 2 * (k : ℝ) := mul_pos (by norm_num) kr
  have wp : 0 < W := div_pos Dpos den
  have scale : 2 * (k : ℝ) * W = D := mul_div_cancel₀ _ den.ne'
  obtain ⟨h, ord, est⟩ := ordered_partition X Y md nw (q := q) (fun _ => rfl)
    kp wp sn total U ne k size.le
  rw [scale] at ord
  refine ⟨h, ord, (le_div_iff₀ Dpos).mpr ?_⟩
  have side (Z : E → V) : load q Z U ≤ T := by
    apply sum_le_sum
    intro e _
    split <;> simp [nq]
  have vol : volume q X Y U ≤ 2 * T := by
    unfold volume
    linarith only [side X, side Y]
  have good : W * backward w X Y U h ≤ 2 * ((1 + 2 * (k : ℝ)) * T) := by
    linarith only [est, ns, sn, mul_le_mul_of_nonneg_left vol kr.le]
  change backward w X Y U h * D ≤ 4 * (k : ℝ) * (1 + 2 * k) * T
  rw [← scale]
  linarith only [mul_le_mul_of_nonneg_left good den.le]


/-! ## One fixed order for a random reference tour -/

section Expected

variable {Ω : Type} [Fintype Ω] [DecidableEq E]

omit [Fintype E] in
private theorem sum_counts_on (s : Finset E) (l : List E) (f : E → ℝ)
    (support : ∀ e ∈ l, e ∈ s) :
    (∑ e ∈ s, (l.count e : ℝ) * f e) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have tailEq := ih (fun e he => support e (List.mem_cons_of_mem _ he))
    have head := support a (by simp)
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, tailEq,
      sum_ite_eq, head, if_true, List.map_cons, List.sum_cons]
    exact add_comm _ _

private theorem exchange (prob : Ω → ℝ) (tour : Ω → List E) (f : E → ℝ) :
    (∑ e, (∑ ω, prob ω * ((tour ω).count e : ℝ)) * f e) =
      ∑ ω, prob ω * ((tour ω).map f).sum := by
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  rw [← mul_sum, sum_counts_on univ (tour ω) f (fun _ _ => mem_univ _)]

/-- The count ignores arcs incident to vertices outside the customer set.
In particular one may retain both depot arcs in each tour. -/
def backwardCount (X Y : E → V) (U : Finset V) (h : V → Nat) (tour : List E) :=
  tour.countP fun e => decide (X e ∈ U ∧ Y e ∈ U ∧ h (Y e) < h (X e))

omit [Fintype E] [DecidableEq E] in
private theorem count_eq (X Y : E → V) (U : Finset V) (h : V → Nat) (tour : List E) :
    (backwardCount X Y U h tour : ℝ) =
    (tour.map fun e => if X e ∈ U ∧ Y e ∈ U ∧ h (Y e) < h (X e) then (1 : ℝ) else 0).sum := by
  unfold backwardCount
  induction tour with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, decide_eq_true_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ih, List.map_cons, List.sum_cons]
    exact add_comm _ _

/-- Finite form of Lemma 5.1 with an explicit coefficient. `tour ω` lists
the arcs in a realization. No independence or even normalization is needed
for this linear inequality. For a probability mass function the two sums
are the expected backward count and expected reference length. -/
theorem expected_partition (X Y : E → V) (md : Tracks.Metric d)
    (prob : Ω → ℝ) (nn : ∀ ω, 0 ≤ prob ω) (tour : Ω → List E)
    (Dpos : 0 < D) (U : Finset V) (ne : U.Nonempty) (size : U.card < 2^k) :
    ∃ h, Ordered d D U h ∧
      (∑ ω, prob ω * (backwardCount X Y U h (tour ω) : ℝ)) ≤
      4 * (k : ℝ) * (1 + 2 * k) *
        (∑ ω, prob ω * ((tour ω).map fun e => d (X e) (Y e)).sum) / D := by
  let weight := fun e => ∑ ω, prob ω * ((tour ω).count e : ℝ)
  have nw (e : E) : 0 ≤ weight e :=
    sum_nonneg fun ω _ => mul_nonneg (nn ω) (Nat.cast_nonneg _)
  obtain ⟨h, ord, cost⟩ := weighted_partition X Y md nw Dpos U ne size
  refine ⟨h, ord, ?_⟩
  simp only [count_eq]
  rw [← exchange, ← exchange]
  simpa only [mul_ite, mul_one, mul_zero, backward, weight] using cost

end Expected

/-! ## Specialization to the project model -/

open Model

/-- Arc occurrences in a walk, including both depot connections. -/
def arcs (a : V) : List V → V → List (V × V)
  | [], b => [(a,b)]
  | x :: xs, b => (a,x) :: arcs x xs b

omit [DecidableEq V] in
theorem arcs_length (G : Directed V ℝ) (a b : V) (xs : List V) :
    ((arcs a xs b).map fun e => G.d e.1 e.2).sum = walk G a xs b := by
  induction xs generalizing a with
  | nil => simp [walk, arcs]
  | cons x xs ih => simp [arcs, walk, ih]

omit [Fintype E] [DecidableEq V] in
private theorem mean_sum (p : V → ℝ) (l : List V) (f : E → List V → ℝ) (s : Finset E) :
    (∑ e ∈ s, mean p l (f e)) = mean p l (fun t => ∑ e ∈ s, f e t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mean_const]
  | @insert e s h ih => simp only [sum_insert h, mean_add, ih]

omit [Fintype E] [DecidableEq V] in
private theorem mean_counts [DecidableEq E] (p : V → ℝ) (l : List V) (tour : List V → List E)
    (f : E → ℝ) (s : Finset E) (support : ∀ t, t.Sublist l → ∀ e ∈ tour t, e ∈ s) :
    (∑ e ∈ s, mean p l (fun t => ((tour t).count e : ℝ)) * f e) =
      mean p l (fun t => ((tour t).map f).sum) := by
  have each (e : E) :
      mean p l (fun t => ((tour t).count e : ℝ)) * f e =
      mean p l (fun t => ((tour t).count e : ℝ) * f e) := by
    rw [mul_comm, ← mean_scale]
    congr 1
    funext t
    exact mul_comm _ _
  simp only [each]
  rw [mean_sum]
  exact mean_congr _ _ _ _ (fun t ht => sum_counts_on s (tour t) f (support t ht))

/-- Lemma 5.1 with the normalized expected reference-length hypothesis
from §3. Only arcs appearing on some sublist are used for the finite
edge type. The ambient vertex type may be infinite. -/
theorem reference_partition (I : Instance V) (o : V) (l : List V)
    (tour : List V → List V) (budget : mean I.p l (fun t => walk I.D o (tour t) o) ≤ 1)
    (Dpos : 0 < D) (U : Finset V) (ne : U.Nonempty) (size : U.card < 2^k) :
    ∃ h, Ordered I.D.d D U h ∧
      mean I.p l (fun t => (backwardCount Prod.fst Prod.snd U h (arcs o (tour t) o) : ℝ)) ≤
      4 * (k : ℝ) * (1 + 2 * k) / D := by
  letI : BEq (V × V) := instBEqOfDecidableEq
  let path := fun t => arcs o (tour t) o
  let S := (l.sublists.flatMap path).toFinset
  have support (t : List V) (ht : t.Sublist l) (e : V × V) (he : e ∈ path t) : e ∈ S :=
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, List.mem_sublists.mpr ht, he⟩)
  let weight := fun e => mean I.p l (fun t => ((path t).count e : ℝ))
  have nw (e : V × V) : 0 ≤ weight e := by
    rw [← mean_const I.p l 0]
    exact mean_mono I l fun _ => Nat.cast_nonneg _
  have md : Tracks.Metric I.D.d := ⟨I.D.self, I.D.pos, I.D.tri⟩
  obtain ⟨h, ord, cost⟩ := weighted_partition (fun e : S => e.val.1) (fun e : S => e.val.2)
    md (fun e => nw e.val) Dpos U ne size
  refine ⟨h, ord, ?_⟩
  have cnt := mean_counts I.p l path
    (fun e => if e.1 ∈ U ∧ e.2 ∈ U ∧ h e.2 < h e.1 then (1 : ℝ) else 0) S support
  have total := mean_counts I.p l path (fun e => I.D.d e.1 e.2) S support
  rw [← sum_attach] at cnt total
  simp only [attach_eq_univ] at cnt total
  simp only [mul_ite, mul_one, mul_zero] at cnt
  simp only [path, arcs_length] at total
  simp only [count_eq]
  unfold path at cnt
  rw [← cnt]
  unfold backward weight path at cost
  rw [total] at cost
  exact cost.trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) budget) Dpos.le)


/-- In a depot tour, counting backward internal arcs gives exactly the
decrease statistic used to cut runs in §6. -/
theorem backward_eq_decreases (h : V → Nat) {o : V} (outside : o ∉ U)
    (a : V) (xs : List V) (inside : ∀ v ∈ xs, v ∈ U) :
    backwardCount Prod.fst Prod.snd U h (arcs a xs o) =
      Tracks.decreases h (if a ∈ U then h a else 0) xs := by
  unfold backwardCount
  induction xs generalizing a with
  | nil => simp [arcs, List.countP_cons, outside, Tracks.decreases]
  | cons x xs ih =>
    have hx := inside x (by simp)
    have tailEq := ih x (fun v hv => inside v (List.mem_cons_of_mem _ hv))
    rw [arcs, List.countP_cons, tailEq]
    by_cases ha : a ∈ U <;>
      simp [Tracks.decreases, hx, ha, Nat.add_comm]

/-- The ordered partition estimate with a concrete logarithmic coefficient,
phrased directly in terms of the statistic in `Tracks.ordered_runs`. -/
theorem reference_decreases (I : Instance V) (o : V) (l : List V)
    (tour : List V → List V) (budget : mean I.p l (fun t => walk I.D o (tour t) o) ≤ 1)
    (Dpos : 0 < D) (U : Finset V) (ne : U.Nonempty) (outside : o ∉ U)
    (inside : ∀ t, t.Sublist l → ∀ v ∈ tour t, v ∈ U) :
    let k := (Nat.log 2 U.card).succ
    ∃ h, Ordered I.D.d D U h ∧
      mean I.p l (fun t => (Tracks.decreases h 0 (tour t) : ℝ)) ≤
      4 * (k : ℝ) * (1 + 2 * k) / D := by
  obtain ⟨h, ord, est⟩ := reference_partition I o l tour budget Dpos U ne
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) U.card)
  refine ⟨h, ord, ?_⟩
  have eq : mean I.p l (fun t => (Tracks.decreases h 0 (tour t) : ℝ)) =
      mean I.p l (fun t => (backwardCount Prod.fst Prod.snd U h (arcs o (tour t) o) : ℝ)) := by
    apply mean_congr
    intro t ht
    rw [backward_eq_decreases h outside o (tour t) (inside t ht), if_neg outside]
  exact eq.le.trans est

end Gap.Partition
