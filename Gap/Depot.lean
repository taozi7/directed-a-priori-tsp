import Gap.Force

/-!
# Depot reduction (§3)

For small total activation mass we use a sum over all pairs. Its
restriction to outcomes of size two is a lower bound on the adaptive
cost. The truncation estimates below are proved directly for Model.mean.

For larger mass we charge the positive part of the increase in optimal
cost beyond twice the cost without one customer. It is bounded by the
two incident edge lengths on the larger optimum. The product identity
then yields a depot of positive original probability with the required
factor six. The two cases are combined in `reduction`.
-/

noncomputable section
namespace Gap.Depot
open Gap.Model
variable {V : Type}

def mass (I : Instance V) : List V → ℝ
  | [] => 0
  | x::xs => I.p x + mass I xs

theorem mass_nonneg (I : Instance V) (l : List V) : 0 ≤ mass I l := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (I.pos _) ih

def clip (d : ℕ) (f : List V → ℝ) (l : List V) :=
  if l.length ≤ d then f l else 0

theorem nonneg (I : Instance V) (l : List V) {f : List V → ℝ} (h : ∀ s, 0 ≤ f s) :
    0 ≤ mean I.p l f := by
  rw [← mean_const I.p l 0]
  exact mean_mono I l h

/-- Keeping only the empty outcome for a nonnegative constant loses
at most the sum of the activation probabilities times that constant. -/
theorem empty (I : Instance V) (l : List V) (c : ℝ) (hc : 0 ≤ c) :
    (1 - mass I l) * mean I.p l (fun _ => c) ≤ mean I.p l (clip 0 (fun _ => c)) := by
  rw [mean_const]
  induction l with
  | nil => simp [mass, mean, clip]
  | cons x xs ih =>
    rw [mass, mean]
    have hz : (fun s : List V => clip 0 (fun _ => c) (x::s)) = fun _ => 0 := by
      funext s; simp [clip]
    rw [hz, mean_const, mul_zero, add_zero]
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (I.le x))
    have hp := mul_nonneg (mul_nonneg (I.pos x) (mass_nonneg I xs)) hc
    linarith only [h,hp]

/-- Passing from degree d to degree d+1. Terms avoiding the first
vertex use the inactive branch. Terms using it use the lower degree. -/
theorem clip_step (I : Instance V) (d : ℕ) (f : List V → ℝ) (g : V → List V → ℝ)
    (hf : ∀ s, 0 ≤ f s) (hg : ∀ x s, 0 ≤ g x s)
    (hcons : ∀ x s, f (x::s) = f s + g x s)
    (hlow : ∀ x l, (1-mass I l)*mean I.p l (g x) ≤ mean I.p l (clip d (g x))) (l : List V) :
    (1-mass I l)*mean I.p l f ≤ mean I.p l (clip (d+1) f) := by
  induction l with
  | nil => simp [mean, mass, clip]
  | cons x xs ih =>
    have h1 : ∀ s, clip d (g x) s ≤ clip (d+1) f (x::s) := by
      intro s
      by_cases h : s.length ≤ d
      · simp [clip, h, hcons, hf]
      simp [clip, h]
    have h2 := (hlow x xs).trans (mean_mono I xs h1)
    have h3 := mul_le_mul_of_nonneg_left h2 (I.pos x)
    have h4 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (I.le x))
    have h5 := mul_nonneg (mul_nonneg (I.pos x) (mass_nonneg I xs)) (nonneg I xs hf)
    have h6 := mul_nonneg (mul_nonneg (I.pos x) (I.pos x)) (nonneg I xs (hg x))
    rw [mass, mean, mean, show (fun s => f (x::s)) = (fun s => f s + g x s) by
      funext s; exact hcons x s, mean_add]
    linarith only [h3,h4,h5,h6]

def row (D : Directed V ℝ) (x : V) : List V → ℝ
  | [] => 0
  | y::ys => row D x ys + (D.d x y + D.d y x)

def pairs (D : Directed V ℝ) : List V → ℝ
  | [] => 0
  | x::xs => pairs D xs + row D x xs

theorem row_nonneg (D : Directed V ℝ) (x : V) (s : List V) : 0 ≤ row D x s := by
  induction s with
  | nil => exact le_rfl
  | cons y ys ih => exact add_nonneg ih (add_nonneg (D.pos _ _) (D.pos _ _))

theorem pairs_nonneg (D : Directed V ℝ) (s : List V) : 0 ≤ pairs D s := by
  induction s with
  | nil => exact le_rfl
  | cons y ys ih => exact add_nonneg ih (row_nonneg _ _ _)

theorem pair_expectation (I : Instance V) (l : List V) :
    (1-mass I l) * mean I.p l (pairs I.D) ≤ mean I.p l (clip 2 (pairs I.D)) := by
  apply clip_step I 1 _ (row I.D) (pairs_nonneg _) (row_nonneg _) (fun _ _ => rfl)
  intro x ys
  apply clip_step I 0 _ (fun y _ => I.D.d x y + I.D.d y x) (row_nonneg _ _)
    (fun _ _ => add_nonneg (I.D.pos _ _) (I.D.pos _ _)) (fun _ _ => rfl)
  exact fun _ _ => empty _ _ _ (add_nonneg (I.D.pos _ _) (I.D.pos _ _))

theorem pairs_perm (D : Directed V ℝ) {s l : List V} (h : s.Perm l) :
    pairs D s = pairs D l := by
  have hr : ∀ x, ∀ {s l : List V}, s.Perm l → row D x s = row D x l := by
    intro x s l hp
    induction hp with
    | nil => rfl
    | cons y h ih => rw [row, row, ih]
    | swap y z ys => simp only [row]; ring
    | trans _ _ h g => exact h.trans g
  induction h with
  | nil => rfl
  | cons y h ih => rw [pairs, pairs, ih, hr y h]
  | swap y z ys => simp only [pairs, row]; ring
  | trans _ _ h g => exact h.trans g

theorem clip_pairs_le (D : Directed V ℝ) (s : List V) : clip 2 (pairs D) s ≤ cycle D s := by
  match s with
  | [] => simp [clip, pairs, cycle]
  | [x] => simp [clip, pairs, row, cycle, walk, D.self]
  | [x,y] => simp [clip, pairs, row, cycle, walk]
  | x::y::z::zs =>
    have h : ¬(x::y::z::zs).length ≤ 2 := by simp
    rw [clip, if_neg h]
    exact Route.cycle_nonneg _ _

theorem cycle_le_pairs (D : Directed V ℝ) (s : List V) : cycle D s ≤ pairs D s := by
  induction s with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [pairs, row, cycle, walk, D.self]
    | cons y ys =>
      have ht : walk D y ys x ≤ walk D y ys y + D.d y x := by
        simpa only [List.append_nil, walk] using Route.chain D y y x ys []
      rw [cycle, walk, pairs, row]
      rw [cycle] at ih
      linarith only [ht, ih, row_nonneg D x ys]

variable [DecidableEq V]

theorem sample_perm (I : Instance V) {s : List V} (hs : s.Sublist I.vertices) :
    (onSample s I.vertices).Perm s := by
  apply (List.perm_ext_iff_of_nodup (I.nodup.filter _) (hs.nodup I.nodup)).mpr
  intro x
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hs.subset h,h⟩⟩

omit [DecidableEq V] in
theorem mean_support (I : Instance V) {f g : List V → ℝ}
    (h : ∀ s, s.Sublist I.vertices → f s ≤ g s) :
    mean I.p I.vertices f ≤ mean I.p I.vertices g := by
  have he : mean I.p I.vertices (fun s => min (f s) (g s)) = mean I.p I.vertices f :=
    mean_congr _ _ _ _ (fun s hs => min_eq_left (h s hs))
  rw [← he]
  exact mean_mono I _ (fun _ => min_le_right _ _)

/-- Lemma 3.2, the small-mass case. Equality at mass 1/2 is allowed. -/
theorem small_mass (I : Instance V) (hm : mass I I.vertices ≤ 1/2)
    {l : List V} (hl : l.Perm I.vertices) : expected I l ≤ 2 * B I := by
  have hup : expected I l ≤ mean I.p I.vertices (pairs I.D) := by
    apply mean_support I
    intro s hs
    exact (cycle_le_pairs _ _).trans_eq
      (pairs_perm I.D ((hl.filter _).trans (sample_perm I hs)))
  have hlow : mean I.p I.vertices (clip 2 (pairs I.D)) ≤ B I := by
    apply mean_support I
    intro s hs
    let t := best (onSample s I.vertices) (cycle I.D)
    have hp : t.Perm s := (best_perm _ _).trans (sample_perm I hs)
    have he : clip 2 (pairs I.D) t = clip 2 (pairs I.D) s := by
      rw [clip,clip,hp.length_eq,pairs_perm _ hp]
    exact he.symm.trans_le (clip_pairs_le _ _)
  have h := (pair_expectation I I.vertices).trans hlow
  have hc := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-mass I I.vertices by linarith)
    (nonneg I I.vertices (pairs_nonneg I.D))
  linarith only [h,hup,hc]

end Gap.Depot
end

noncomputable section
namespace Gap.Depot
open Gap.Model
variable {V : Type}

/-! ## The deterministic detour charge -/

theorem insert_walk (D : Directed V ℝ) (u v x y : V) (l r : List V) :
    walk D u (l ++ y::x::r) v ≤ walk D u (l ++ y::r) v + D.d y x + D.d x y := by
  induction l generalizing u with
  | nil =>
    simp only [List.nil_append,walk]
    linarith only [Route.insert_front D x y v r]
  | cons z zs ih =>
    simp only [List.cons_append, walk]
    linarith only [ih z]

theorem insert_cycle (D : Directed V ℝ) (x y : V) (l r : List V) :
    cycle D (l ++ y::x::r) ≤ cycle D (l ++ y::r) + D.d y x + D.d x y := by
  cases l with
  | nil =>
    simp only [List.nil_append,cycle,walk]
    linarith only [Route.insert_front D x y y r]
  | cons z zs => exact insert_walk D z z x y zs r

/-- Insert x after y in an optimal order, returning through z.
Only the cost from z back to y uses an additional copy of the optimum. -/
theorem detour (D : Directed V ℝ) {s l : List V} (x y z : V)
    (h : s.Perm (x::l)) (hy : y ∈ l) (hz : z ∈ l) :
    minCost s (cycle D) ≤ 2 * minCost l (cycle D) + D.d y x + D.d x z := by
  let b := best l (cycle D)
  have hb : b.Perm l := best_perm _ _
  have hy' := hb.mem_iff.mpr hy
  have hd := Route.arc_cycle D (hb.mem_iff.mpr hz) hy'
  obtain ⟨u,v,he⟩ := List.mem_iff_append.mp hy'
  have hp : (u ++ y::x::v).Perm s := by
    have h1 : (u ++ y::x::v).Perm (x::(u ++ y::v)) := by
      simpa using (List.perm_middle (a := x) (l₁ := u ++ [y]) (l₂ := v))
    rw [← he] at h1
    exact h1.trans ((hb.cons x).trans h.symm)
  refine (min_le _ _ _ hp).trans ((insert_cycle D x y u v).trans ?_)
  rw [← he]
  change cycle D b + _ + _ ≤ 2 * cycle D b + _ + _
  linarith only [hd, D.tri x z y]

def sumW (f : V → ℝ) : List V → ℝ
  | [] => 0
  | x::xs => f x + sumW f xs

theorem sumW_perm (f : V → ℝ) {s l : List V} (h : s.Perm l) : sumW f s = sumW f l := by
  induction h with
  | nil => rfl
  | cons y h ih => rw [sumW, sumW, ih]
  | swap y z ys => simp only [sumW]; ring
  | trans _ _ h g => exact h.trans g

/-- Sum local charges over a directed cycle. The induction keeps
both endpoint edges to pay for the initial vertex at the end. -/
theorem charge_cycle (D : Directed V ℝ) (f : V → ℝ) (s : List V)
    (hn : s.Nodup) (hsolo : ∀ x, s = [x] → f x ≤ 0)
    (hc : ∀ x y z, x ∈ s → y ∈ s → z ∈ s → x ≠ y → x ≠ z →
      f x ≤ D.d y x + D.d x z) : sumW f s ≤ 2 * cycle D s := by
  have aux : ∀ (x y v : V) (ys : List V),
      (x::y::ys).Nodup → v ∉ y::ys → v ∈ s → (x::y::ys) ⊆ s →
      ∃ z ∈ y::ys, sumW f (y::ys) + D.d x y + D.d z v ≤ 2 * walk D x (y::ys) v := by
    intro x y v ys
    induction ys generalizing x y with
    | nil =>
      intro h hv hv' hsub
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at h hv
      refine ⟨y,by simp,?_⟩
      rw [sumW, sumW, walk, walk]
      linarith only [hc y x v (hsub (by simp)) (hsub (by simp)) hv'
        (Ne.symm h.1) (Ne.symm hv)]
    | cons w ws ih =>
      intro h hv hv' hsub
      have hm := List.nodup_cons.mp h
      have hx : x ≠ y := fun e => hm.1 (by simp [e])
      have hy : y ≠ w := fun e => (List.nodup_cons.mp hm.2).1 (by simp [e])
      obtain ⟨z,hz,hb⟩ := ih y w hm.2 (fun e => hv (List.mem_cons_of_mem _ e)) hv'
        (fun _ he => hsub (List.mem_cons_of_mem _ he))
      refine ⟨z,List.mem_cons_of_mem _ hz,?_⟩
      rw [sumW,walk]
      linarith only [hb,hc y x w (hsub (by simp)) (hsub (by simp)) (hsub (by simp)) hx.symm hy]
  match s with
  | [] => simp [sumW, cycle]
  | [x] => simpa [sumW,cycle,walk,D.self] using hsolo x rfl
  | x::y::ys =>
    have hx := (List.nodup_cons.mp hn).1
    obtain ⟨z,hz,hb⟩ := aux x y x ys hn hx (by simp) (fun _ h => h)
    have hz' : x ≠ z := fun e => hx (e.symm ▸ hz)
    have hy : x ≠ y := fun e => hx (by simp [e])
    rw [sumW,cycle]
    linarith only [hb,hc x z y (by simp) (List.mem_cons_of_mem _ hz) (by simp) hz' hy]

variable [DecidableEq V]

def without (x : V) (s : List V) := s.filter (fun y => decide (y ≠ x))

def loss (I : Instance V) (s : List V) (x : V) :=
  max 0 (post I s - 2 * post I (without x s))

theorem loss_bound (I : Instance V) {s : List V} (hs : s.Sublist I.vertices) :
    sumW (loss I s) s ≤ 2 * post I s := by
  let b := best (onSample s I.vertices) (cycle I.D)
  have hp : b.Perm s := (best_perm _ _).trans (sample_perm I hs)
  have hb : post I s = cycle I.D b := rfl
  rw [← sumW_perm (loss I s) hp,hb]
  refine charge_cycle I.D _ b (hp.symm.nodup (hs.nodup I.nodup)) ?_ ?_
  · intro x hx
    have h0 : post I s = 0 := by rw [hb,hx,cycle,walk,I.D.self]
    have hn : 0 ≤ post I (without x s) := Route.cycle_nonneg I.D _
    rw [loss,h0,max_le_iff]
    constructor <;> linarith
  · intro x y z hx hy hz hxy hxz
    have hx' := hp.mem_iff.mp hx
    have hn := hs.nodup I.nodup
    have hdel : (onSample (without x s) I.vertices).Perm (s.erase x) := by
      apply (List.perm_ext_iff_of_nodup (I.nodup.filter _) (hn.erase _)).mpr
      intro a
      simp only [onSample, without, List.mem_filter, decide_eq_true_eq,hn.mem_erase_iff]
      exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨hs.subset h.2,h.2,h.1⟩⟩
    have hperm := (sample_perm I hs).trans ((List.perm_cons_erase hx').trans (hdel.symm.cons x))
    have hh := detour I.D x y z hperm
      (hdel.mem_iff.mpr (hn.mem_erase_iff.mpr ⟨hxy.symm,hp.mem_iff.mp hy⟩))
      (hdel.mem_iff.mpr (hn.mem_erase_iff.mpr ⟨hxz.symm,hp.mem_iff.mp hz⟩))
    rw [loss,max_le_iff]
    exact ⟨add_nonneg (I.D.pos _ _) (I.D.pos _ _),by unfold post; linarith only [hh]⟩


/-! ## Forcing a single coordinate in the product law -/

def setFn (f : List V → ℝ) := ∀ s t : List V, (∀ y, y ∈ s ↔ y ∈ t) → f s = f t

theorem forced_identity (p : V → ℝ) (x : V) {l : List V} (hn : l.Nodup) (hx : x ∈ l)
    (f : List V → ℝ) (hf : setFn f) :
    mean (fun y => if y = x then 1 else p y) l f = mean p l (fun s => f (x::s)) ∧
    p x * mean p l (fun s => f (x::s)) = mean p l (fun s => if x ∈ s then f s else 0) := by
  induction l generalizing f with
  | nil => simp at hx
  | cons y ys ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases e : y = x
    · subst y
      have hu : ∀ l : List V, x ∉ l → ∀ g : List V → ℝ,
          mean (fun y => if y = x then 1 else p y) l g = mean p l g := by
        intro t h
        induction t with
        | nil => intro; rfl
        | cons z zs hg =>
          intro g
          have hne : z ≠ x := fun e => h (by simp [e])
          have h' : x ∉ zs := fun hm => h (List.mem_cons_of_mem z hm)
          rw [mean, mean, if_neg hne, hg h' g, hg h' (fun s => g (z::s))]
      have h0 : mean p ys (fun s => if x ∈ s then f s else 0) = 0 := by
        refine (mean_congr _ _ _ (fun _ => 0) ?_).trans (mean_const _ _ _)
        intro s hs
        exact if_neg (fun h => hn'.1 (hs.subset h))
      have h1 : (fun s => f (x::x::s)) = fun s => f (x::s) := by
        funext s
        apply hf
        intro z
        simp
      have he : (fun s => if x ∈ x::s then f (x::s) else 0) = fun s => f (x::s) := by
        funext s; simp
      simp only [mean, if_pos rfl,if_true,hu ys hn'.1,h0,h1,he]
      constructor <;> ring
    · have ht := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
      have a := ih hn'.2 ht f hf
      have b := ih hn'.2 ht (fun s => f (y::s)) (by
        intro s t h
        apply hf
        intro z
        simp only [List.mem_cons,h])
      have hs : (fun s => f (x::y::s)) = fun s => f (y::x::s) := by
        funext s; apply hf; intro z
        simp only [List.mem_cons]
        tauto
      have hm : (fun s => if x ∈ y::s then f (y::s) else 0) =
          fun s => if x ∈ s then f (y::s) else 0 := by
        funext s; simp [Ne.symm e]
      simp only [mean, if_neg e, hs, hm, a.1,b.1]
      constructor
      · trivial
      rw [← a.2, ← b.2]
      ring

theorem post_setFn (I : Instance V) : setFn (post I) := by
  intro s t h
  have he : onSample s I.vertices = onSample t I.vertices := by
    apply List.filter_congr
    intro x _
    simp [h]
  unfold post
  rw [he]

theorem loss_setFn (I : Instance V) (x : V) : setFn (fun s => loss I s x) := by
  intro s t h
  have he : post I (without x s) = post I (without x t) := by
    apply post_setFn
    intro y
    simp [without,h]
  change loss I s x = loss I t x
  unfold loss
  rw [he,post_setFn I _ _ h]

theorem loss_single (I : Instance V) (x : V) (s : List V) :
    post I (x::s) ≤ 2*post I s + loss I (x::s) x := by
  by_cases hx : x ∈ s
  · have he : post I (x::s) = post I s := by
      apply post_setFn
      intro y
      simp only [List.mem_cons]
      exact ⟨fun h => h.elim (fun e => e.symm ▸ hx) id,Or.inr⟩
    have hp : 0 ≤ post I s := Route.cycle_nonneg I.D _
    have hm : 0 ≤ loss I (x::s) x := le_max_left _ _
    linarith
  have he : without x (x::s) = s := by
    simp only [without,List.filter_cons,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
    apply List.filter_eq_self.mpr
    intro y hy
    exact decide_eq_true (show y ≠ x from fun h => hx (h ▸ hy))
  rw [loss,he]
  linarith only [le_max_right (0:ℝ) (post I (x::s)-2*post I s)]


theorem force_mean (I : Instance V) {x : V} (hx : x ∈ I.vertices)
    (f : List V → ℝ) (hf : setFn f) :
    mean (force I x).p I.vertices f = mean I.p I.vertices (fun s => f (x::s)) :=
  (forced_identity I.p x I.nodup hx f hf).1

def expectedLoss (I : Instance V) (x : V) :=
  mean I.p I.vertices (fun s => loss I (x::s) x)

theorem loss_sum (I : Instance V) :
    sumW (fun x => I.p x * expectedLoss I x) I.vertices ≤ 2 * B I := by
  have aux : ∀ l : List V, l ⊆ I.vertices →
      sumW (fun x => I.p x * expectedLoss I x) l =
      mean I.p I.vertices (fun s => sumW (fun x => if x ∈ s then loss I s x else 0) l) := by
    intro l
    induction l with
    | nil => intro _; simp only [sumW, mean_const]
    | cons y ys ih =>
      intro hl
      have h := (forced_identity I.p y I.nodup (hl (by simp)) _ (loss_setFn I y)).2
      simp only [sumW,mean_add]
      rw [ih (fun _ he => hl (List.mem_cons_of_mem _ he)), expectedLoss, h]
  have he : ∀ s l : List V, sumW (fun x => if x ∈ s then loss I s x else 0) l =
      sumW (loss I s) (onSample s l) := by
    intro s l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      unfold onSample at *
      by_cases hx : x ∈ s <;> simp [sumW,hx,ih]
  rw [aux I.vertices (fun _ h => h), B, ← mean_scale]
  apply mean_support
  intro s hs
  rw [he,sumW_perm _ (sample_perm I hs)]
  exact loss_bound I hs

omit [DecidableEq V] in
theorem weighted_choice (I : Instance V) (f : V → ℝ) (t : ℝ)
    (hm : 0 < mass I I.vertices)
    (hs : sumW (fun x => I.p x * f x) I.vertices ≤ t * mass I I.vertices) :
    ∃ x ∈ I.vertices, 0 < I.p x ∧ f x ≤ t := by
  by_contra h
  have aux : ∀ l : List V, l ⊆ I.vertices → 0 < mass I l →
      t * mass I l < sumW (fun x => I.p x * f x) l := by
    intro l
    induction l with
    | nil => simp [mass]
    | cons x xs ih =>
      intro hl hpos
      have htail := ih (fun _ he => hl (List.mem_cons_of_mem _ he))
      have hzero : ∀ u : List V, mass I u = 0 →
          sumW (fun x => I.p x * f x) u = 0 := by
        intro u
        induction u with
        | nil => intro; rfl
        | cons y ys ih' =>
          intro hu
          rw [mass] at hu
          have he : I.p y = 0 := by linarith [I.pos y,mass_nonneg I ys]
          have he' : mass I ys = 0 := by linarith
          rw [sumW,he,zero_mul,ih' he',zero_add]
      rw [mass] at hpos
      rw [mass,sumW,mul_add,mul_comm t (I.p x)]
      rcases (I.pos x).eq_or_lt with h0 | h1
      · rw [← h0,zero_mul,zero_mul,zero_add,zero_add]
        exact htail (by linarith)
      have ht : t < f x := lt_of_not_ge (fun hn => h ⟨x,hl (by simp),h1,hn⟩)
      apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht h1)
      rcases (mass_nonneg I xs).eq_or_lt with ht0 | ht1
      · rw [hzero xs ht0.symm,← ht0,mul_zero]
      exact (htail ht1).le
  exact not_le_of_gt (aux _ (fun _ h => h) hm) hs

/-- Lemma 3.2, the large-mass case. The chosen vertex already has
positive activation probability in the unmodified instance. -/
theorem large_mass_pos (I : Instance V) (hm : 1/2 ≤ mass I I.vertices) :
    ∃ x ∈ I.vertices, 0 < I.p x ∧ B (force I x) ≤ 6 * B I := by
  have hh : sumW (fun x => I.p x * expectedLoss I x) I.vertices ≤
      4 * B I * mass I I.vertices := by
    apply (loss_sum I).trans
    linarith only [mul_le_mul_of_nonneg_left hm (B_nonneg I)]
  obtain ⟨x,hx,hp,he⟩ := weighted_choice I _ _ (by linarith) hh
  refine ⟨x,hx,hp,?_⟩
  change mean (force I x).p I.vertices (post I) ≤ _
  rw [force_mean I hx _ (post_setFn I)]
  have h := mean_mono I I.vertices (f := fun s => post I (x::s))
    (g := fun s => 2 * post I s + loss I (x::s) x) (loss_single I x)
  rw [mean_add,mean_scale] at h
  unfold expectedLoss at he
  unfold B at *
  linarith only [he,h]

theorem large_mass (I : Instance V) (hm : 1/2 ≤ mass I I.vertices) :
    ∃ x ∈ I.vertices, B (force I x) ≤ 6 * B I := by
  obtain ⟨x,hx,_,h⟩ := large_mass_pos I hm
  exact ⟨x,hx,h⟩

theorem reduction (I : Instance V) :
    (∀ l, l.Perm I.vertices → expected I l ≤ 2 * B I) ∨
    ∃ x ∈ I.vertices, 0 < I.p x ∧ (force I x).p x = 1 ∧
      P I ≤ P (force I x) ∧ B (force I x) ≤ 6 * B I := by
  rcases le_total (mass I I.vertices) (1/2) with h | h
  · exact .inl (fun _ hl => small_mass I h hl)
  obtain ⟨x,hx,hp,he⟩ := large_mass_pos I h
  exact .inr ⟨x,hx,hp,by simp [force],force_P I x,he⟩

end Gap.Depot
end
