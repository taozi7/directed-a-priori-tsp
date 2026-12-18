import Gap.LayerTape
import Gap.Loss
import Gap.Chronology

/-!
# Serving one region

A record keeps its own path for each original run. These paths can be
placed back in row-major tour order even though decisions are made one
region at a time. A discarded region uses the original endpoints and
selects no customers.
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows Gap.Target.Input Gap.Segments
open scoped Classical
variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k t : ℝ}
  {g N B r : ℕ} {b : ℕ → ℕ} {c : Cells I s b N}
  {rs : List (List ℕ)} {X : GridData s r B}

def leftEnd (N : ℕ) (X : GridData s r B) (i : Fin r) (a : Fin B)
    (v : Customer s) := ((row N X i a).headD v).val
def rightEnd (N : ℕ) (X : GridData s r B) (i : Fin r) (a : Fin B)
    (v : Customer s) := ((row N X i a).getLastD v).val

def regionPool (c : Cells I s b N) (a : Fin B) (v : Customer s) : Prop :=
  ∃ j < N, v.val ∈ c.cell (a.val*N+j)

def largeVisits (N : ℕ) (X : GridData s r B) (a : Fin B) (mark : ℕ → Fin r → Prop) :=
  ∑ j ∈ Finset.range N, ∑ i, if mark j i then ((X i a j).length:ℝ) else 0

structure Strip (c : Cells I s b N) (L t : ℝ) (g : ℕ) (X : GridData s r B)
    (a : Fin B) (f : Fin r → Customer s) where
  jobs : Fin r → List (Customer s)
  mark : ℕ → Fin r → Prop
  n : ℝ
  back : ∀ j < N, ∀ i, mark j i → ∀ x ∈ X i a j, ∀ y ∈ X i a j,
    I.D.d y.val x.val ≤ 2*diameter L g
  count : (nVisits N X a:ℝ) ≤ (if Short I N t X a then 0 else (nVisits N X a:ℝ)) +
    (2*(L^6)^2)*(4*N) + (N:ℝ)^2/100 + largeVisits N X a mark + n*(4*N)
  cap : n ≤ N
  reward : let y := ∑ i, ((jobs i).length:ℝ)
           n*(10*N*g)/2 - (2*(L^6)^2+1)*L^6*Assembly.dyadic (Nat.log 2 I.vertices.length)*
             (10*N*g) ≤ y ∧ y ≤ n*(10*N*g)
  owned : Realize.Assigned (regionPool c a) jobs
  plan : ∀ i, Plan I.D N ((N:ℝ)^2*t)
    (leftEnd N X i a (f i)) [] (rightEnd N X i a (f i)) ((jobs i).map Subtype.val)

theorem skip_strip (h : Input I o s T L k g) (c : Cells I s b N)
    (a : Fin B) (f : Fin r → Customer s) (bad : ¬Short I N t X a) :
    Nonempty (Strip c L t g X a f) := by
  have lp : 0 < L := by linarith [h.growth]
  refine ⟨⟨fun _ => [],fun _ _ => False,0,by simp,?_,Nat.cast_nonneg _,?_,
    by constructor <;> simp,fun _ => .gap _ _ []⟩⟩
  · simp only [bad, if_false, largeVisits, Finset.sum_const_zero, zero_mul, add_zero]
    have h₁ : 0 ≤ (2*(L^6)^2)*(4*(N:ℝ)) := by positivity
    linarith only [h₁,sq_nonneg (N:ℝ)]
  · simp only [List.length_nil,Nat.cast_zero,Finset.sum_const_zero,zero_mul,zero_div,
      zero_sub,le_refl,and_true,neg_nonpos]
    unfold Assembly.dyadic
    positivity

private def project (p : Step (Customer s)) : Step ℕ :=
  ⟨p.stop.val,p.clients.map Subtype.val⟩

private theorem project_walk (I : Instance ℕ) (x y : Customer s) (l : List (Customer s)) :
    walk I.D x.val (l.map Subtype.val) y.val = walk (subD I s) x l y := by
  induction l generalizing x with
  | nil => rfl
  | cons u us ih => rw [List.map_cons,walk,walk,ih]; rfl

private theorem project_steps {a z : Customer s} {p : List (Step (Customer s))}
    {η : ℝ} (h : Steps (subD I s) η a p z) :
    Steps I.D η a.val (p.map project) z.val := by
  induction h with
  | nil => exact .nil _
  | @cons a z step tail cheap _ ih =>
    refine .cons ?_ ih
    intro xs sub
    obtain ⟨l,hl,rfl⟩ := List.sublist_map_iff.mp sub
    change walk I.D a.val (l.map Subtype.val) step.stop.val ≤ _
    rw [project_walk,List.length_map]
    exact cheap l hl

theorem project_plan {a z : Customer s} {p : List (Step (Customer s))}
    {η : ℝ} (h : Steps (subD I s) η a p z) (hp : p.length ≤ N) :
    Plan I.D N η a.val [] z.val ((selected p).map Subtype.val) := by
  have eq : (selected p).map Subtype.val = selected (p.map project) := by
    rw [selected,selected,List.map_flatMap,List.flatMap_map]; rfl
  rw [eq]
  exact .track [] (by rwa [List.length_map]) (project_steps h)

theorem eq_cell {v i j : ℕ} (h : v ∈ c.cell i) (k : v ∈ c.cell j) : i = j :=
  ((c.mem_iff i v).mp h).2.2.symm.trans ((c.mem_iff j v).mp k).2.2

theorem pool_disjoint {a a' : Fin B} {v : Customer s}
    (x : regionPool c a v) (y : regionPool c a' v) : a = a' := by
  obtain ⟨j,hj,hx⟩ := x
  obtain ⟨l,hl,hy⟩ := y
  have e := eq_cell hx hy
  apply Fin.ext
  rcases lt_trichotomy a.val a'.val with h|h|h
  · have z := Nat.mul_le_mul_right N (show a.val + 1 ≤ a'.val from h)
    rw [Nat.add_mul,one_mul] at z
    omega
  · exact h
  · have z := Nat.mul_le_mul_right N (show a'.val + 1 ≤ a.val from h)
    rw [Nat.add_mul,one_mul] at z
    omega

theorem label_eq (h : Input I o s T L k g) : (labels I:ℝ) = L^6 := by
  rw [h.log,labels,logN,Nat.cast_pow]

theorem reset_scale (h : Input I o s T L k g) (hl : 819200 ≤ L) (q : ℕ)
    (small : (q:ℝ) ≤ 1 + 4/diameter L g) :
    (10:ℝ)^q ≤ Assembly.dyadic (Nat.log 2 I.vertices.length) := by
  apply Assembly.exp_cap _ h.diameter_pos _ small
  · rw [h.log] at hl
    have hh : 819200 ≤ Nat.log 2 I.vertices.length := by exact_mod_cast hl
    omega
  · rw [← h.log,diameter,div_mul_cancel₀ _ (by linarith : L ≠ 0)]
    have hu : 1 ≤ u g := by unfold u; exact_mod_cast Nat.le_add_right 1 _
    linarith

end Gap.Target
