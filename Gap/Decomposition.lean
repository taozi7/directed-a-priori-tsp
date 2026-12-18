import Gap.Ranks

/-!
# Section 7.1 — from an integral flow to routes

We use a strictly increasing integer node order as the acyclicity
certificate. A cut argument yields a positive-flow path from the first
remaining source to some remaining sink. We remove one copy of that path
and recurse on the source list. The zero-balance remainder vanishes by
testing conservation against the node order. The output records a genuine
permutation of the sinks and the exact multiplicity of every arc.
-/

namespace Gap.Ranks.Network
open scoped Classical
noncomputable section

variable {α : Type} {I C A N : Type}

theorem total_append (l r : List α) (f : α → Int) :
    total (l ++ r) f = total l f + total r f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, total_cons, ih]
    omega

theorem total_sub (l : List α) (f g : α → Int) :
    total l (fun a => f a - g a) = total l f - total l g := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [total_cons, ih]
    omega

theorem total_nonneg {l : List α} {g : α → Int} (h : ∀ a, 0 ≤ g a) :
    0 ≤ total l g := by
  rw [← total_zero l]
  exact total_le fun a _ => h a

theorem total_pos {l : List α} {g : α → Int} (h : ∀ a, 0 ≤ g a)
    {a : α} (ha : a ∈ l) (hpos : 0 < g a) : 0 < total l g := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [total_cons]
    rcases List.mem_cons.mp ha with rfl | hm
    · have := total_nonneg (l := l) h
      omega
    · have := ih hm
      have := h b
      omega

theorem count_absent {l : List α} {a : α} (ha : a ∉ l) :
    count l (fun b => b = a) = 0 := by
  unfold count
  rw [← total_zero l]
  apply total_eq
  intro b hb
  have hne : b ≠ a := by rintro rfl; exact ha hb
  simp [ind, hne]

variable {D : Network I C A N} {f : Flow C A} {x y z : N}
  {l : List (C ⊕ A)} {order : N → Int}

def Increasing (D : Network I C A N) (order : N → Int) : Prop :=
  ∀ e, order (D.tail e) < order (D.head e)

def Balance (D : Network I C A N) (f : Flow C A) (s t : List I) : Prop :=
  ∀ p, D.dot f (D.diff p) =
    total t (fun i => p (D.dst i)) - total s (fun i => p (D.src i))

inductive Walk (D : Network I C A N) (f : Flow C A) : N → N → List (C ⊕ A) → Prop
  | nil (x : N) : Walk D f x x []
  | cons (e : C ⊕ A) {y l} (pos : 0 < f e) (rest : Walk D f (D.head e) y l) :
      Walk D f (D.tail e) y (e :: l)

theorem Walk.snoc (h : D.Walk f x y l) {e : C ⊕ A}
    (he : D.tail e = y) (hp : 0 < f e) :
    D.Walk f x (D.head e) (l ++ [e]) := by
  induction h with
  | nil => subst_vars; exact .cons e hp (.nil _)
  | cons a hpos _ ih => exact .cons a hpos (ih he)

theorem Walk.forget (h : D.Walk f x y l) : D.Walk (fun _ => 1) x y l := by
  induction h with
  | nil => exact .nil _
  | cons a _ _ ih => exact .cons a (by decide) ih

theorem Walk.lower (h : D.Walk f x y l) (ho : D.Increasing order)
    {e : C ⊕ A} (he : e ∈ l) : order x ≤ order (D.tail e) := by
  induction h with
  | nil => simp at he
  | cons a _ _ ih =>
    rcases List.mem_cons.mp he with rfl | hm
    · exact Int.le_refl _
    · have := ih hm
      have := ho a
      omega

/-- Positivity of the dot product at a single edge, given nonnegative
contributions on all edges. -/
theorem dot_pos {g : Flow C A} (hn : ∀ e, 0 ≤ f e * g e)
    {e : C ⊕ A} (hp : 0 < f e * g e) : 0 < D.dot f g := by
  have h1 := total_nonneg (l := D.customers.items) (fun c => hn (.inl c))
  have h2 := total_nonneg (l := D.free.items) (fun a => hn (.inr a))
  unfold dot
  cases e with
  | inl v =>
    have := total_pos (fun c => hn (.inl c)) (D.customers.full v) hp
    omega
  | inr a =>
    have := total_pos (fun b => hn (.inr b)) (D.free.full a) hp
    omega

/-- The indicator of the positive-flow reachable set is nondecreasing
on used edges. A remaining source in that set forces a sink in it. -/
theorem find_walk {i : I} {s t : List I} (hf : ∀ e, ok e (f e))
    (hb : D.Balance f (i :: s) t) :
    ∃ j, j ∈ t ∧ ∃ l, D.Walk f (D.src i) (D.dst j) l := by
  let reach (x : N) := ∃ l, D.Walk f (D.src i) x l
  let p (x : N) := ind (reach x)
  have hn (x : N) : 0 ≤ p x := by unfold p ind; split <;> omega
  have hu (x : N) : p x ≤ 1 := by unfold p ind; split <;> omega
  have hnedge (e : C ⊕ A) : 0 ≤ f e * D.diff p e := by
    have h := (hf e).1
    by_cases he : 0 < f e
    · apply Int.mul_nonneg h
      unfold diff
      by_cases ht : reach (D.tail e)
      · obtain ⟨l, hl⟩ := ht
        have hh : reach (D.head e) := ⟨_, hl.snoc rfl he⟩
        have heq : p (D.head e) = 1 := by simp [p, ind, hh]
        have := hu (D.tail e)
        omega
      · have heq : p (D.tail e) = 0 := by simp [p, ind, ht]
        have := hn (D.head e)
        omega
    · have hz : f e = 0 := by omega
      simp [hz]
  have hdot : 0 ≤ D.dot f (D.diff p) := by
    have h1 := total_nonneg (l := D.customers.items) (fun c => hnedge (.inl c))
    have h2 := total_nonneg (l := D.free.items) (fun a => hnedge (.inr a))
    unfold dot
    omega
  have hs : p (D.src i) = 1 := by
    have h : reach (D.src i) := ⟨[], .nil _⟩
    simp [p, ind, h]
  have hrest := total_nonneg (l := s) (fun j => hn (D.src j))
  by_cases h : ∃ j, j ∈ t ∧ reach (D.dst j)
  · exact h
  · have hz : total t (fun j => p (D.dst j)) = 0 := by
      rw [← total_zero t]
      apply total_eq
      intro j hj
      have hh : ¬ reach (D.dst j) := fun hr => h ⟨j, hj, hr⟩
      simp [p, ind, hh]
    rw [hb p, hz, total_cons, hs] at hdot
    omega

/-- Removing a path preserves all capacity constraints and changes
the balance precisely at its endpoints. -/
theorem Walk.remove (h : D.Walk f x y l) (ho : D.Increasing order)
    (hf : ∀ e, ok e (f e)) :
    ∃ g, (∀ e, ok e (g e)) ∧
      (∀ p, D.dot g (D.diff p) = D.dot f (D.diff p) - (p y - p x)) ∧
      ∀ e, f e = g e + count l (fun a => a = e) := by
  induction h with
  | nil => exact ⟨f, hf, by simp, by simp [count]⟩
  | @cons e y l hp rest ih =>
    obtain ⟨g, hg, hd, hc⟩ := ih
    have hn : e ∉ l := by
      intro he
      have := rest.lower ho he
      have := ho e
      omega
    have he := hc e
    rw [count_absent hn] at he
    refine ⟨bump g e (-1), ?_, ?_, ?_⟩
    · intro a
      by_cases ha : a = e
      · subst a
        simp only [bump, if_true, ok]
        exact ⟨by omega, fun hw => by have := (hg e).2 hw; omega⟩
      · simpa [bump, ha] using hg a
    · intro p
      rw [dot_bump, hd, Int.neg_one_mul]
      unfold diff
      omega
    · intro a
      have h := hc a
      unfold count at *
      rw [total_cons]
      by_cases ha : a = e
      · subst a
        simp [ind, bump] at h ⊢
        omega
      · simpa [ind, bump, ha, Ne.symm ha] using h

theorem no_circulation (ho : D.Increasing order) (hf : ∀ e, ok e (f e))
    (hb : D.Balance f [] []) (e : C ⊕ A) : f e = 0 := by
  have hn (a : C ⊕ A) : 0 ≤ f a * D.diff order a := by
    have := ho a
    exact Int.mul_nonneg (hf a).1 (by unfold diff; omega)
  have hz := hb order
  simp only [total_nil] at hz
  have h := (hf e).1
  by_cases hp : 0 < f e
  · have hh : 0 < D.diff order e := by have := ho e; unfold diff; omega
    have := dot_pos (D := D) hn (Int.mul_pos hp hh)
    omega
  · omega

/-- The three lists have matching positions. Each walk starts at the
indicated source and finishes at the indicated sink. -/
inductive Routes (D : Network I C A N) :
    List I → List I → List (List (C ⊕ A)) → Prop
  | nil : Routes D [] [] []
  | cons {i j : I} {s t L l}
      (w : D.Walk (fun _ => 1) (D.src i) (D.dst j) l) (r : Routes D s t L) :
      Routes D (i :: s) (j :: t) (l :: L)

theorem decompose_aux {s t : List I} (ho : D.Increasing order)
    (hf : ∀ e, ok e (f e)) (hb : D.Balance f s t) :
    ∃ u L, u.Perm t ∧ D.Routes s u L ∧
      ∀ e, f e = count L.flatten (fun a => a = e) := by
  induction s generalizing f t with
  | nil =>
    have h := hb (fun _ => 1)
    simp [dot, diff] at h
    have ht : t = [] := by
      cases t with
      | nil => rfl
      | cons _ _ => simp at h; omega
    subst t
    refine ⟨[], [], .refl _, .nil, ?_⟩
    intro e
    rw [no_circulation ho hf hb e]
    simp [count]
  | cons i is ih =>
    obtain ⟨j, hj, l, hw⟩ := find_walk hf hb
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hj
    obtain ⟨g, hg, hd, hc⟩ := hw.remove ho hf
    have hb' : D.Balance g is (pre ++ post) := by
      intro p
      rw [hd, hb, total_append, total_cons, total_cons, total_append]
      omega
    obtain ⟨u, L, hu, hr, he⟩ := ih hg hb'
    refine ⟨j :: u, l :: L, List.perm_cons_append_cons j hu,
      .cons hw.forget hr, ?_⟩
    intro e
    rw [hc e, he e, List.flatten_cons]
    unfold count
    rw [total_append, Int.add_comm]

/-- Exact decomposition into walks, in source order, and a permutation
of sink labels. No customer-capacity arc can be reused. -/
theorem decompose (ho : D.Increasing order) (hf : D.Feasible f) :
    ∃ u L, u.Perm D.labels.items ∧ D.Routes D.labels.items u L ∧
      ∀ e, f e = count L.flatten (fun a => a = e) := by
  apply decompose_aux ho hf.1
  intro p
  rw [hf.2 p]
  unfold terminals
  rw [total_sub]

/-- Retain only rewarded arcs, in order. -/
def served : List (C ⊕ A) → List C
  | [] => []
  | .inl v :: l => v :: served l
  | .inr _ :: l => served l

theorem served_count (l : List (C ⊕ A)) (v : C) :
    count (served l) (fun u => u = v) = count l (fun e => e = .inl v) := by
  induction l with
  | nil => simp [served, count]
  | cons e l ih =>
    unfold count at *
    cases e <;> simp [served, ind, Sum.inl.injEq] at ih ⊢ <;> exact ih

theorem served_append (l r : List (C ⊕ A)) :
    served (l ++ r) = served l ++ served r := by
  induction l with
  | nil => simp [served]
  | cons e l ih => cases e <;> simp [served, ih]

theorem served_flatten (L : List (List (C ⊕ A))) :
    served L.flatten = (L.map served).flatten := by
  induction L <;> simp [served, served_append, *]

theorem no_repeats {l : List α} (h : ∀ a, count l (fun b => b = a) ≤ 1) :
    l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      have hu := h a
      have hp := count_pos (P := fun b => b = a) hm rfl
      unfold count at hu hp
      rw [total_cons, show ind (a = a) = 1 by simp [ind]] at hu
      omega
    · apply ih
      intro b
      have hu := h b
      unfold count at *
      rw [total_cons] at hu
      change ind (a = b) + total l (fun x => ind (x = b)) ≤ 1 at hu
      change total l (fun x => ind (x = b)) ≤ 1
      have hn : 0 ≤ ind (a = b) := by unfold ind; split <;> omega
      omega

theorem length_by_counts (d : Domain α) (l : List α) :
    total d.items (fun a => count l (fun b => b = a)) = l.length := by
  unfold count
  rw [total_swap d.items l (fun a b => ind (b = a)), ← total_one l]
  apply total_eq
  intro b _
  simpa [ind, eq_comm] using (total_delta d b (fun _ => 1))

/-- Extraction of exactly the flow reward in distinct customers. -/
theorem routing (ho : D.Increasing order) (hf : D.Feasible f) :
    ∃ u L, u.Perm D.labels.items ∧ D.Routes D.labels.items u L ∧
      (∀ e, f e = count L.flatten (fun a => a = e)) ∧
      (L.map served).flatten.Nodup ∧
      ((L.map served).flatten.length : Int) = D.dot f weight := by
  obtain ⟨u, L, hu, hw, hc⟩ := decompose ho hf
  refine ⟨u, L, hu, hw, hc, ?_, ?_⟩
  · rw [← served_flatten]
    apply no_repeats
    intro v
    rw [served_count, ← hc]
    exact (hf.1 _).2 rfl
  · rw [← served_flatten, ← length_by_counts D.customers, score]
    exact total_eq fun v _ => by rw [served_count, ← hc]

end
end Gap.Ranks.Network

namespace Gap.Ranks
open Network
open scoped Classical
noncomputable section

/-! ## The labelled network built directly from reachability -/

variable {I C α : Type}

/-- Exhaustively enumerating a type, then removing duplicate entries. -/
def enumerate (l : List α) (h : ∀ a, a ∈ l) : Domain α :=
  let good := distinct_cover l
  ⟨Classical.choose good, (Classical.choose_spec good).1,
    fun a => (Classical.choose_spec good).2 a (h a)⟩

def index (a : α) : List α → Nat
  | [] => 0
  | x :: l => if a = x then 0 else index a l + 1

theorem index_injective {x y : α} {l : List α} (hx : x ∈ l) (hy : y ∈ l)
    (he : index x l = index y l) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases h1 : x = a <;> by_cases h2 : y = a
    · exact h1.trans h2.symm
    · simp [index, h1, h2] at he
    · simp [index, h1, h2] at he
    · exact ih ((List.mem_cons.mp hx).resolve_left h1)
        ((List.mem_cons.mp hy).resolve_left h2) (by simpa [index, h1, h2] using he)

/-- Data of one class, after restricting to nonempty labels. The relation
can be any reflexive, transitive reachability relation. In particular, its
witness walks need not stay in the customer set. -/
structure Cell (I C : Type) where
  labels : Domain I
  customers : Domain C
  R : C → C → Prop
  refl : ∀ v, R v v
  trans : ∀ u v w, R u v → R v w → R u w
  a : I → C
  b : I → C
  direct : ∀ i, R (a i) (b i)

/-- The four constructors ensure that terminals are separate from
customer nodes even for a singleton visit. -/
inductive Vertex (I C : Type)
  | src (i : I)
  | dst (i : I)
  | input (v : C)
  | output (v : C)

namespace Cell
variable (B : Cell I C)

def num (v : C) : Nat := index v B.customers.items

def vertices : Domain (Vertex I C) :=
  enumerate ((B.labels.items.map Vertex.src ++ B.labels.items.map Vertex.dst) ++
    (B.customers.items.map Vertex.input ++ B.customers.items.map Vertex.output)) (by
      intro v
      cases v <;> simp [B.labels.full, B.customers.full])

/-- Exactly the permitted zero-reward arcs. -/
inductive Allowed (B : Cell I C) : Vertex I C → Vertex I C → Prop
  | bypass (v : C) : Allowed B (.input v) (.output v)
  | enter (i : I) (v : C) (h : B.R (B.a i) v) : Allowed B (.src i) (.input v)
  | leave (v : C) (i : I) (h : B.R v (B.b i)) : Allowed B (.output v) (.dst i)
  | direct (i j : I) (h : B.R (B.a i) (B.b j)) : Allowed B (.src i) (.dst j)
  | next (u v : C) (h : Earlier B.R B.num u v) : Allowed B (.output u) (.input v)

def allowed (e : Vertex I C × Vertex I C) : Prop := B.Allowed e.1 e.2
abbrev Arc := {e : Vertex I C × Vertex I C // B.allowed e}

def arcs : Domain B.Arc :=
  let pairs := B.vertices.items.flatMap (fun x => B.vertices.items.map (fun y => (x,y)))
  let ls := pairs.filter (fun e => decide (B.allowed e))
  have mem (e) (h : e ∈ ls) : B.allowed e := of_decide_eq_true (List.mem_filter.mp h).2
  enumerate (ls.attachWith B.allowed mem) (by
    intro e
    rw [List.mem_attachWith]
    apply List.mem_filter.mpr
    refine ⟨?_, decide_eq_true e.property⟩
    exact List.mem_flatMap.mpr ⟨e.val.1, B.vertices.full _,
      List.mem_map.mpr ⟨e.val.2, B.vertices.full _, rfl⟩⟩)

def network : Network I C B.Arc (Vertex I C) where
  labels := B.labels
  customers := B.customers
  free := B.arcs
  src := Vertex.src
  dst := Vertex.dst
  tail := Sum.elim Vertex.input (fun e => e.val.1)
  head := Sum.elim Vertex.output (fun e => e.val.2)
  direct := fun i => ⟨(.src i, .dst i), .direct i i (B.direct i)⟩
  direct_tail := fun _ => rfl
  direct_head := fun _ => rfl
  parallel := fun v => ⟨(.input v, .output v), .bypass v⟩
  parallel_tail := fun _ => rfl
  parallel_head := fun _ => rfl

theorem ordered : B.network.OrderedArcs B.R B.num B.a B.b where
  numbering u v _ _ h := index_injective (B.customers.full u) (B.customers.full v) h
  enter i v h := ⟨⟨(.src i, .input v), .enter i v h⟩, rfl, rfl⟩
  leave i v h := ⟨⟨(.output v, .dst i), .leave v i h⟩, rfl, rfl⟩
  move u v h := ⟨⟨(.output u, .input v), .next u v h⟩, rfl, rfl⟩

def predecessors (v : C) : Int :=
  count B.customers.items (fun u => Earlier B.R B.num u v)

theorem pred_strict {u v : C} (h : Earlier B.R B.num u v) :
    B.predecessors u < B.predecessors v := by
  have hstep (x : C) :
      ind (Earlier B.R B.num x u) + ind (x = u) ≤ ind (Earlier B.R B.num x v) := by
    by_cases hx : x = u
    · subst x
      simp [ind, h, earlier_irrefl]
    · by_cases he : Earlier B.R B.num x u
      · have ht := earlier_trans B.trans he h
        simp [ind, hx, he, ht]
      · simp only [ind, if_neg he, if_neg hx]
        split <;> omega
  have hs : B.predecessors u + count B.customers.items (fun x => x = u) ≤
      B.predecessors v := by
    unfold predecessors count
    rw [← total_add]
    exact total_le (fun x _ => hstep x)
  have hp := count_pos (P := fun x => x = u) (B.customers.full u) rfl
  omega

def order : Vertex I C → Int
  | .src _ => 0
  | .input v => 2 * B.predecessors v + 1
  | .output v => 2 * B.predecessors v + 2
  | .dst _ => 2 * (B.customers.items.length : Int) + 3

theorem order_allowed {x y : Vertex I C} (h : B.Allowed x y) :
    B.order x < B.order y := by
  have hb (v : C) : 0 ≤ B.predecessors v ∧
      B.predecessors v ≤ B.customers.items.length := count_bounds _ _
  cases h with
  | bypass => simp only [order]; omega
  | enter i v _ => have := hb v; simp only [order]; omega
  | leave v i _ => have := hb v; simp only [order]; omega
  | direct => simp only [order]; omega
  | next _ _ h => have := B.pred_strict h; simp only [order]; omega

/-- The count of strict predecessors gives a topological ordering without
invoking a separate topological sorting theorem. -/
theorem increasing : B.network.Increasing B.order := by
  intro e
  cases e with
  | inl v => exact B.order_allowed (.bypass v)
  | inr a => exact B.order_allowed a.property

def point : Vertex I C → C
  | .src i => B.a i
  | .dst i => B.b i
  | .input v | .output v => v

theorem arc_reaches {x y : Vertex I C} (h : B.Allowed x y) :
    B.R (B.point x) (B.point y) := by
  cases h with
  | bypass v => exact B.refl v
  | enter _ _ h | leave _ _ h | direct _ _ h => exact h
  | next _ _ h => exact h.1

/-- Shortcutting unrewarded vertices preserves reachability in order. -/
theorem walk_reaches {f : Flow C B.Arc} {x y : Vertex I C} {l : List (C ⊕ B.Arc)}
    (h : B.network.Walk f x y l) :
    (B.point x :: (served l ++ [B.point y])).Pairwise B.R := by
  induction h with
  | nil => simp [served, B.refl]
  | @cons e y l _ _ ih =>
    cases e with
    | inl v =>
      change (v :: (served l ++ [B.point y])).Pairwise B.R at ih
      change (v :: v :: (served l ++ [B.point y])).Pairwise B.R
      refine List.pairwise_cons.mpr ⟨?_, ih⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact B.refl _
      · exact (List.pairwise_cons.mp ih).1 w hw
    | inr a =>
      change (B.point a.val.2 :: (served l ++ [B.point y])).Pairwise B.R at ih
      change (B.point a.val.1 :: (served l ++ [B.point y])).Pairwise B.R
      obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp ih
      exact List.pairwise_cons.mpr ⟨fun w hw =>
        B.trans _ _ _ (B.arc_reaches a.property) (hfirst w hw), hrest⟩

/-- The lists specify, in parallel, the starting labels, ending labels
and lists of rewarded customers on the corresponding routes. -/
inductive Connected (B : Cell I C) (P : C → C → Prop) :
    List I → List I → List (List C) → Prop
  | nil : Connected B P [] [] []
  | cons {i j : I} {s t : List I} {V : List (List C)} {vs : List C}
      (step : (B.a i :: (vs ++ [B.b j])).Pairwise P) (rest : Connected B P s t V) :
      Connected B P (i :: s) (j :: t) (vs :: V)

/-- Instantiate `P` with reachability itself or with the ordinary-cell
distance bound. The latter requires the metric implication separately. -/
theorem connects {s t : List I} {L : List (List (C ⊕ B.Arc))}
    (h : B.network.Routes s t L) (P : C → C → Prop)
    (imp : ∀ x y, B.R x y → P x y) :
    B.Connected P s t (L.map served) := by
  induction h with
  | nil => exact .nil
  | cons hw _ ih => exact .cons ((B.walk_reaches hw).imp (fun {x y} => imp x y)) ih

/-- The input needed from the sample geometry and class disjointness.
The quantification permits arbitrary visits, not just the optimal routes. -/
def Visits (X : C → Prop) : Prop :=
  ∃ visit : I → List C, (∀ v, X v → ∃ i, v ∈ visit i) ∧
    ∀ i, (B.a i :: (visit i ++ [B.b i])).Pairwise B.R

theorem represented {X : C → Prop} (h : B.Visits X) : B.network.Represented X := by
  obtain ⟨v, hc, hp⟩ := h
  exact ⟨B.R, B.num, B.a, B.b, v, B.ordered, hc, hp⟩

/-- Combined Section 7.1 statement on the concrete labelled network.
The same optimum yields a permutation with all the reward on distinct
customers, and a system of bins valid simultaneously for every sample
covered by original visits. -/
theorem integral_routes :
    ∃ f p L u W, B.network.Optimal f ∧
      u.Perm B.labels.items ∧ B.network.Routes B.labels.items u W ∧
      (∀ e, f e = count W.flatten (fun a => a = e)) ∧
      (W.map served).flatten.Nodup ∧
      ((W.map served).flatten.length : Int) = B.network.dot f weight ∧
      (∀ P, (∀ x y, B.R x y → P x y) →
        B.Connected P B.labels.items u (W.map served)) ∧
      B.network.Residual f p ∧ L.Nodup ∧ B.network.Covers p L ∧
      (∀ v, (B.network.exceptional p v ∧ ∀ j, ¬B.network.bin p j v) ∨
        (¬B.network.exceptional p v ∧ ∃ j, j ∈ L ∧ B.network.bin p j v ∧
          ∀ k, B.network.bin p k v → k = j)) ∧
      (∀ j, 0 ≤ B.network.capacity p j ∧ B.network.capacity p j ≤ B.labels.items.length) ∧
      (∀ j, j ∉ L → B.network.capacity p j = 0) ∧
      count B.customers.items (B.network.exceptional p) + total L (B.network.capacity p)
        ≤ B.network.dot f weight ∧
      ∀ X, B.Visits X → ∀ j,
        count B.customers.items (fun v => X v ∧ B.network.bin p j v)
          ≤ B.network.capacity p j := by
  obtain ⟨f, p, L, hf, hp, hl, hc, hpart, hcap, hzero, hbudget, hfit⟩ :=
    B.network.integral_ranks
  obtain ⟨u, W, hu, hw, hm, hn, hr⟩ := routing B.increasing hf.1
  exact ⟨f, p, L, u, W, hf, hu, hw, hm, hn, hr, B.connects hw, hp, hl, hc,
    hpart, hcap, hzero, hbudget, fun X h => hfit X (B.represented h)⟩

end Cell
end
end Gap.Ranks
