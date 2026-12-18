import Gap.Board

/-!
# Counting visits and discarding long regions

The internal lengths of the rows are charged to disjoint portions of the
shortened reference walk. Each long region has at most 4N² visits.
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows Gap.Target.Input
open scoped Classical
variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {N r B : ℕ}
  {b : ℕ → ℕ} {t : ℝ} {c : Cells I s b N} {rs : List (List ℕ)}
  {X : GridData s r B}

def Short (I : Instance ℕ) (N : ℕ) (t : ℝ) (X : GridData s r B) (a : Fin B) : Prop :=
  ∀ i, Tracks.inside (subD I s).d (row N X i a) ≤ t

def nVisits (N : ℕ) (X : GridData s r B) (a : Fin B) : ℕ :=
  ∑ j ∈ Finset.range N, ∑ i, (X i a j).length


private theorem by_fin {α : Type} [AddCommMonoid α] {n : ℕ} (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange n), List.toFinset_finRange]

theorem row_length (N : ℕ) (X : GridData s r B) (i : Fin r) (a : Fin B) :
    (row N X i a).length = ∑ j ∈ Finset.range N, (X i a j).length := by
  have hr : (List.range N).toFinset = Finset.range N := by ext j; simp
  rw [row,List.length_flatMap,← List.sum_toFinset _ List.nodup_range,hr]

theorem region_visits (N : ℕ) (X : GridData s r B) (a : Fin B) :
    nVisits N X a = ∑ i, (row N X i a).length := by
  rw [nVisits, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => (row_length N X i a).symm)

theorem visit_eq (board : Board c w rs X) :
    (∑ a, nVisits N X a) = rs.flatten.length := by
  rw [← board.flat, List.length_map, rows, List.length_flatMap, by_fin]
  simp only [region_visits, List.length_flatMap, by_fin]
  exact Finset.sum_comm

theorem visit_total (board : Board c w rs X) (runs : Runs c o w (mass I.p s) rs) :
    3*mass I.p s/8 ≤ ∑ a, (nVisits N X a:ℝ) := by
  rw [← Nat.cast_sum, visit_eq board]
  exact runs.many

theorem visit_cap (board : Board c w rs X) (a : Fin B) :
    (nVisits N X a:ℝ) ≤ 4*(N:ℝ)^2 := by
  have hn : nVisits N X a ≤ ∑ _ ∈ Finset.range N, 4*N :=
    Finset.sum_le_sum (fun j hj => board.cap a j (Finset.mem_range.mp hj))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hn
  have hb : (nVisits N X a:ℝ) ≤ (N:ℝ)*(4*N) := by exact_mod_cast hn
  linarith only [hb]

private theorem inside_map (I : Instance ℕ) (xs : List (Customer s)) :
    Tracks.inside I.D.d (xs.map Subtype.val) = Tracks.inside (subD I s).d xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih =>
      change I.D.d x.val y.val + Tracks.inside I.D.d ((y::ys).map Subtype.val) =
        I.D.d x.val y.val + Tracks.inside (subD I s).d (y::ys)
      rw [ih y]

private theorem inside_pos {α : Type} (D : Gap.Directed α ℝ) (xs : List α) :
    0 ≤ Tracks.inside D.d xs := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs =>
    induction xs generalizing x with
    | nil => exact le_rfl
    | cons y ys ih => exact add_nonneg (D.pos x y) (ih y)

private theorem route_cost (I : Instance ℕ) (x y : ℕ) (xs : List ℕ) :
    Tracks.route I.D.d x xs y = walk I.D x xs y := by
  induction xs generalizing x with
  | nil => rfl
  | cons z zs ih => rw [Tracks.route, walk, ih]

private theorem flatten_rows (N : ℕ) (X : GridData s r B) (is : List (Fin r)) :
    (is.flatMap (fun i => (List.finRange B).map
      (fun a => (row N X i a).map Subtype.val))).flatten =
    (is.flatMap fun i => (List.finRange B).flatMap (row N X i)).map Subtype.val := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.flatten_append,ih,List.flatMap_cons,List.map_append,
      List.map_flatMap (g := row N X i),List.flatMap_def (f := fun a => (row N X i a).map Subtype.val)]

/-- Sum of all internal edges charged to the shortened reference tour.
The outer summation is by region even though tour order is by run. -/
theorem row_budget (board : Board c w rs X) (runs : Runs c o w (mass I.p s) rs) :
    (∑ a, ∑ i, Tracks.inside (subD I s).d (row N X i a)) ≤ 4 := by
  let parts := (List.finRange r).flatMap fun i =>
    (List.finRange B).map fun a => (row N X i a).map Subtype.val
  have he : parts.flatten = rs.flatten := (flatten_rows N X _).trans board.flat
  have md : Tracks.Metric I.D.d := ⟨I.D.self,I.D.pos,I.D.tri⟩
  have h₁ := Tracks.inside_budget md o o (segments := parts)
    (xs := rs.flatten) (he ▸ List.Sublist.refl _)
  rw [route_cost] at h₁
  refine le_trans ?_ (h₁.trans runs.short)
  apply le_of_eq
  rw [Finset.sum_comm]
  simp only [parts,List.flatMap_def,List.map_flatten,List.sum_flatten,List.map_map,
    Function.comp_def,inside_map,by_fin]

theorem long_loss (board : Board c w rs X) (runs : Runs c o w (mass I.p s) rs)
    (ht : 0 < t) :
    (∑ a, if Short I N t X a then 0 else (nVisits N X a:ℝ)) ≤ 16*(N:ℝ)^2/t := by
  let length := fun a i => Tracks.inside (subD I s).d (row N X i a)
  have nonneg : ∀ a i, 0 ≤ length a i := fun a i => inside_pos (subD I s) _
  have step (a : Fin B) : (if Short I N t X a then 0 else (nVisits N X a:ℝ)) * t ≤
      4*(N:ℝ)^2 * (∑ i, length a i) := by
    by_cases hs : Short I N t X a
    · rw [if_pos hs,zero_mul]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => nonneg a i))
    · rw [if_neg hs]
      obtain ⟨i,hi⟩ := Classical.not_forall.mp hs
      have hle : t ≤ ∑ u, length a u :=
        (le_of_not_ge hi).trans (Finset.single_le_sum (f := length a)
          (fun u _ => nonneg a u) (Finset.mem_univ i))
      exact mul_le_mul (visit_cap board a) hle ht.le (by positivity)
  rw [le_div_iff₀ ht,Finset.sum_mul]
  refine (Finset.sum_le_sum (fun a _ => step a)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (row_budget board runs)
    (by positivity : 0 ≤ 4*(N:ℝ)^2)).trans_eq (by ring)

end Gap.Target
end
