import Gap.Model
import Mathlib.Tactic.Positivity

/-!
# Monotonicity and rescaling in the original product model
-/
noncomputable section
namespace Gap.Model
variable {V : Type}

theorem cycle_shortcut (D : Directed V ℝ) {l r : List V} (h : l.Sublist r) :
    cycle D l ≤ cycle D r := by
  induction h with
  | slnil => exact le_rfl
  | @cons u v x _ ih =>
    refine ih.trans ?_
    cases v with
    | nil => simp [cycle, walk, D.self]
    | cons y ys =>
      have he := Route.chain D y x y ys []
      simp only [List.append_nil, walk] at he
      rw [cycle, cycle, walk, add_comm]
      exact he
  | cons₂ a sub _ => exact Route.shortcut D sub a a

theorem larger_means (I J : Instance V) (l : List V)
    (h : ∀ x ∈ l, I.p x ≤ J.p x)
    {f : List V → ℝ} (fm : ∀ s t, s.Sublist t → f s ≤ f t) :
    mean I.p l f ≤ mean J.p l f := by
  induction l generalizing f with
  | nil => exact le_rfl
  | cons x xs ih =>
    have sub : ∀ y ∈ xs, I.p y ≤ J.p y := fun y hy => h y (List.mem_cons_of_mem x hy)
    have h0 := ih sub fm
    have h1 := ih sub (f := fun s => f (x :: s)) (fun _ _ g => fm _ _ (.cons₂ _ g))
    have h2 := mean_mono J xs (f := f) (g := fun s => f (x::s))
      (fun s => fm _ _ (.cons x (.refl s)))
    rw [mean, mean]
    have ha := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (I.le x))
    have hb := mul_le_mul_of_nonneg_left h1 (I.pos x)
    have hc := mul_nonneg (sub_nonneg.mpr (h x (by simp))) (sub_nonneg.mpr h2)
    linarith only [ha, hb, hc]

def scaleMetric (D : Directed V ℝ) (r : ℝ) (hr : 0 ≤ r) : Directed V ℝ where
  d x y := r * D.d x y
  self x := by rw [D.self, mul_zero]
  pos x y := mul_nonneg hr (D.pos _ _)
  tri x y z := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (D.tri x y z) hr

def rescale (I : Instance V) (r : ℝ) (hr : 0 ≤ r) : Instance V :=
  { I with D := scaleMetric I.D r hr }

theorem cycle_scale (D : Directed V ℝ) {r : ℝ} (hr : 0 ≤ r) (l : List V) :
    cycle (scaleMetric D r hr) l = r * cycle D l := by
  have aux (x y : V) (xs : List V) :
      walk (scaleMetric D r hr) x xs y = r * walk D x xs y := by
    induction xs generalizing x with
    | nil => rfl
    | cons z zs ih => rw [walk, walk, ih, mul_add]; rfl
  cases l with
  | nil => simp [cycle]
  | cons x xs => exact aux x x xs

theorem min_scale (l : List V) {r : ℝ} (hr : 0 ≤ r) (f g : List V → ℝ)
    (h : ∀ x, f x = r*g x) : minCost l f = r * minCost l g := by
  apply le_antisymm
  · exact (min_le _ _ _ (best_perm l g)).trans_eq (h _)
  · unfold minCost
    rw [h]
    exact mul_le_mul_of_nonneg_left (min_le _ _ _ (best_perm l f)) hr

variable [DecidableEq V]

theorem nested {s t : List V} (h : s ⊆ t) (l : List V) :
    onSample s (onSample t l) = onSample s l := by
  unfold onSample
  rw [List.filter_filter]
  apply List.filter_congr
  intro i _
  by_cases hi : i ∈ s
  · simp [hi, h hi]
  · simp [hi]

theorem P_mono {I J : Instance V} (hv : J.vertices = I.vertices)
    (hd : J.D = I.D) (hp : ∀ x ∈ I.vertices, I.p x ≤ J.p x) :
    P I ≤ P J := by
  let l := best J.vertices (expected J)
  have a : l.Perm I.vertices := hv ▸ best_perm J.vertices (expected J)
  refine (min_le I.vertices (expected I) l a).trans ?_
  change expected I l ≤ expected J l
  unfold expected
  rw [hv, hd]
  apply larger_means I J _ hp
  intro s t h
  apply cycle_shortcut
  rw [← nested h.subset l]
  exact List.filter_sublist

theorem post_sub (I : Instance V) {s t : List V} (h : s ⊆ t) :
    post I s ≤ post I t := by
  let l := best (onSample t I.vertices) (cycle I.D)
  have hp : l.Perm (onSample t I.vertices) := best_perm _ _
  have he : (onSample s l).Perm (onSample s I.vertices) := by
    rw [← nested h I.vertices]
    exact hp.filter _
  exact (min_le _ (cycle I.D) _ he).trans (cycle_shortcut _ List.filter_sublist)

theorem B_mono {I J : Instance V} (hv : J.vertices = I.vertices)
    (hd : J.D = I.D) (hp : ∀ x ∈ I.vertices, I.p x ≤ J.p x) :
    B I ≤ B J := by
  have e : post J = post I := by unfold post; rw [hd, hv]
  unfold B
  rw [e, hv]
  exact larger_means _ _ _ hp (fun _ _ h => post_sub I h.subset)

theorem P_scale (I : Instance V) {r : ℝ} (hr : 0 ≤ r) :
    P (rescale I r hr) = r * P I := by
  apply min_scale I.vertices hr
  intro l
  change mean I.p I.vertices (fun s => cycle (scaleMetric I.D r hr) (onSample s l)) =
    r * mean I.p I.vertices (fun s => cycle I.D (onSample s l))
  simp only [cycle_scale, mean_scale]

theorem B_scale (I : Instance V) {r : ℝ} (hr : 0 ≤ r) :
    B (rescale I r hr) = r * B I := by
  have e : post (rescale I r hr) = fun s => r * post I s := by
    funext s
    exact min_scale _ hr (cycle (scaleMetric I.D r hr)) (cycle I.D) (cycle_scale _ _)
  unfold B
  rw [e, mean_scale]
  rfl
end Gap.Model

namespace Gap.Depot
open Gap.Model
variable {V : Type} [DecidableEq V]

noncomputable def force (I : Instance V) (x : V) : Instance V :=
  { I with
    p := fun y => if y = x then 1 else I.p y
    pos := by intro y; split; exact zero_le_one; exact I.pos y
    le := by intro y; split; exact le_rfl; exact I.le y }

theorem force_le (I : Instance V) (x y : V) : I.p y ≤ (force I x).p y := by
  change I.p y ≤ if y = x then 1 else I.p y
  split; exact I.le _; exact le_rfl

theorem force_P (I : Instance V) (x : V) : P I ≤ P (force I x) :=
  P_mono rfl rfl (fun y _ => force_le I x y)

theorem force_B (I : Instance V) (x : V) : B I ≤ B (force I x) :=
  B_mono rfl rfl (fun y _ => force_le I x y)

end Gap.Depot
