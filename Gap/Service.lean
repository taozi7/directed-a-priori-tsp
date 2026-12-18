import Gap.Product
import Gap.Segments
import Mathlib.Tactic.Positivity

/-!
# Restored tracks and the cost of the fixed-order list (§9.3)

A Plan is a certificate of how a reference walk is cut into restored
tracks and gaps. Every gap and every track with no active designation
uses the original endpoints. The certificate is quantified before s.
-/
noncomputable section
namespace Gap.Segments
open Gap.Model
variable {V : Type} {D : Directed V ℝ} {a b c : V} {η : ℝ}

theorem pairwise_price (a b : V) (xs : List V)
    (h : (a :: (xs ++ [b])).Pairwise (fun x y => D.d x y ≤ η)) :
    walk D a xs b ≤ ((xs.length : ℝ)+1)*η := by
  induction xs generalizing a with
  | nil => simpa [walk] using h
  | cons x xs ih =>
    have hh := List.pairwise_cons.mp h
    have he : D.d a x ≤ η := hh.1 x (by simp)
    have tail := ih x hh.2
    rw [walk, List.length_cons, Nat.cast_succ]
    linarith only [he, tail]

/-- Ordinary step with a boundary link. The reachability information
has been converted into pairwise directed-distance inequalities. -/
theorem ordinary (hη : 0 ≤ η) (entry : V) (t : Step V)
    (link : D.d a entry ≤ η)
    (h : (entry :: (t.clients ++ [t.stop])).Pairwise (fun x y => D.d x y ≤ η)) :
    Cheap D η a t := by
  intro xs sub
  have hl := pairwise_price entry t.stop xs
    (h.sublist ((sub.append_right [t.stop]).cons₂ entry))
  exact (Route.insert_front D a entry _ _).trans (by linarith only [hl, link, hη])

theorem short_walk (hη : 0 ≤ η) (t : Step V)
    (h : walk D a t.clients t.stop ≤ 4*η) : Cheap D η a t := by
  intro xs sub
  exact (Route.shortcut D sub a _).trans
    (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hη))

theorem skipped (D : Directed V ℝ) (a : V) (hη : 0 ≤ η) : Cheap D η a ⟨a,[]⟩ :=
  short_walk hη _ (by simpa [walk, D.self] using (show 0 ≤ 4*η by positivity))

theorem via (a b c : V) (l r : List V) :
    walk D a (l ++ b :: r) c = walk D a l b + walk D b r c := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, walk, ih, add_assoc]

variable [DecidableEq V]
theorem steps_price {ts : List (Step V)} (w : Steps D η a ts b) (s : List V) :
    walk D a (onSample s (selected ts)) b ≤
      (4*ts.length + ((onSample s (selected ts)).length:ℝ))*η := by
  induction w with
  | nil x => simp [onSample, selected, walk, D.self]
  | @cons a b t ts h _ ih =>
    have e : onSample s (selected (t :: ts)) =
        onSample s t.clients ++ onSample s (selected ts) := by
      simp [onSample, selected]
    rw [e, List.length_cons, List.length_append, Nat.cast_succ, Nat.cast_add]
    refine (Route.chain D a t.stop b _ _).trans ?_
    exact (add_le_add (h (onSample s t.clients) List.filter_sublist) ih).trans_eq (by ring)

/-- Gaps are unchanged. A track has the same *ordered* pair of endpoints
as the part of the reference list that it replaces. A concatenation retains
the shared boundary in the reference list but not in the service list. -/
inductive Plan (D : Directed V ℝ) (N : ℕ) (η : ℝ) :
    V → List V → V → List V → Prop
  | gap (a b : V) (xs : List V) : Plan D N η a xs b []
  | track {a b : V} (xs : List V) {ts : List (Step V)}
      (size : ts.length ≤ N) (w : Steps D η a ts b) : Plan D N η a xs b (selected ts)
  | join {a b c : V} {xs ys l r : List V} (h : Plan D N η a xs b l)
      (k : Plan D N η b ys c r) : Plan D N η a (xs ++ b :: ys) c (l ++ r)

theorem Plan.realized {xs l : List V} {N : ℕ} (h : Plan D N η a xs b l)
    (hη : 0 ≤ η) (hn : 1 ≤ N) (s : List V) :
    walk D a (onSample s l) b ≤ walk D a xs b + 5*N*η*(onSample s l).length := by
  induction h with
  | gap a b xs =>
    simpa [onSample, walk] using Route.direct D a b xs
  | @track a b xs ts size w =>
    by_cases e : onSample s (selected ts) = []
    · rw [e]
      simpa [walk] using Route.direct D a b xs
    have t : (1:ℝ) ≤ (onSample s (selected ts)).length := by
      exact_mod_cast (List.length_pos_iff.mpr e)
    have n1 : (1:ℝ) ≤ N := by exact_mod_cast hn
    have n2 : (ts.length:ℝ) ≤ N := Nat.cast_le.mpr size
    have cap : 4*ts.length + ((onSample s (selected ts)).length:ℝ) ≤
        5*(N:ℝ)*(onSample s (selected ts)).length := by
      have a1 := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) t
      have a2 := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ)
        (onSample s (selected ts)).length) n1
      linarith
    refine (steps_price w s).trans ?_
    have non := Route.nonneg D a b xs
    linarith only [mul_le_mul_of_nonneg_right cap hη, non]
  | @join a b c xs ys l r _ _ ih1 ih2 =>
    have e : onSample s (l ++ r) = onSample s l ++ onSample s r := List.filter_append _ _
    rw [e, via, List.length_append, Nat.cast_add]
    exact (Route.chain D a b c _ _).trans ((add_le_add ih1 ih2).trans_eq (by ring))

theorem active_mean_le (I : Instance V) (l : List V) (p : ℝ)
    (sub : l ⊆ I.vertices) (cap : ∀ v ∈ l, I.p v ≤ p) :
    mean I.p I.vertices (fun s => ((onSample s l).length:ℝ)) ≤ p*l.length := by
  induction l with
  | nil => simp [onSample, mean_const]
  | cons v vs ih =>
    have e : (fun s => ((onSample s (v :: vs)).length:ℝ)) =
        fun s => event (fun w => trial v w = true) s + ((onSample s vs).length:ℝ) := by
      funext s
      by_cases h : v ∈ s <;> simp [onSample, trial, event, h, add_comm]
    have hc : mean I.p I.vertices (event (fun w => trial v w = true)) = I.p v :=
      actual_p I (sub (by simp))
    have tail := ih (fun _ h => sub (List.mem_cons_of_mem v h))
      (fun y hy => cap y (List.mem_cons_of_mem v hy))
    rw [e, mean_add, hc, List.length_cons, Nat.cast_succ]
    linarith only [tail, cap v (by simp)]

theorem expected_price {I : Instance V} {o : V} {xs l : List V} {N : ℕ}
    (h : Plan I.D N η o xs o l) (hη : 0 ≤ η) (hn : 1 ≤ N)
    (base : walk I.D o xs o ≤ 4) (sub : l ⊆ I.vertices)
    {M g k : ℝ} (hk : 0 < k) (cap : ∀ v ∈ l, I.p v ≤ 1/k)
    (number : l.length ≤ 20*M*g) :
    depotCost I o l ≤ 4 + 100 * N * η * M * g / k := by
  have est := mean_mono I I.vertices (h.realized hη hn)
  rw [mean_add, mean_const, mean_scale] at est
  have cnt := (active_mean_le I l _ sub cap).trans
    (mul_le_mul_of_nonneg_left number (by positivity))
  refine est.trans ?_
  exact (add_le_add base (mul_le_mul_of_nonneg_left cnt
    (by positivity : 0 ≤ 5*(N:ℝ)*η))).trans_eq (by ring)
end Gap.Segments
