import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Gap.Assembly
import Gap.Segments

/-!
# From marked transitions to designated customers

A local certificate gives one customer list per prescribed transition, the
common boundary vertices of consecutive layers, and the cost of using each
allowed step with any subset of its customers. The lists before restoration
are disjoint. We prove the corresponding properties for the lists after
restoration, even if several paths share a transition.
-/

noncomputable section
namespace Gap.Realize
open Segments

variable {V : Type} {α : Type*} {D : Directed V ℝ} {η : ℝ}
  {pool : V → Prop} {jobs : α → List V} {a d z : α → α}
  {left mid right : α → V} {t : Reset.Step α} {l : Reset.Tape α}

/-- The designated occurrences are distinct both within and between lists. -/
structure Assigned (pool : V → Prop) (jobs : α → List V) : Prop where
  inside : ∀ i, ∀ v ∈ jobs i, pool v
  nodup : ∀ i, (jobs i).Nodup
  unique : ∀ i j v, v ∈ jobs i → v ∈ jobs j → i = j

theorem Assigned.flatten (h : Assigned pool jobs) {indices : List α}
    (nd : indices.Nodup) : (indices.flatMap jobs).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => h.nodup i, ?_⟩
  apply nd.pairwise_of_forall_ne
  intro i _ j _ ne
  exact List.disjoint_left.mpr fun {v} hi hj => ne (h.unique i j v hi hj)

/-- Concatenation respects exclusive service if later lists cannot use any
customer in the first lists. -/
theorem Assigned.append {f g : α → List V} (hf : Assigned pool f)
    (hg : Assigned (fun v => pool v ∧ ∀ i, v ∉ f i) g) :
    Assigned pool (fun i => f i ++ g i) where
  inside i v hv := (List.mem_append.mp hv).elim (hf.inside i v)
    (fun e => (hg.inside i v e).1)
  nodup i := List.nodup_append.mpr ⟨hf.nodup i, hg.nodup i,
    List.disjoint_left.mpr fun {v} hi hj => (hg.inside i v hj).2 i hi⟩
  unique i j v hi hj := by
    rcases List.mem_append.mp hi with hi | hi <;> rcases List.mem_append.mp hj with hj | hj
    · exact hf.unique i j v hi hj
    · exact False.elim ((hg.inside j v hj).2 i hi)
    · exact False.elim ((hg.inside i v hi).2 j hj)
    · exact hg.unique i j v hi hj

/-- One cell, with left and right boundaries for every label. Because Cheap
quantifies over all sublists, the prescribed link can also be used unmarked. -/
structure Layer (D : Directed V ℝ) (η : ℝ) (pool : V → Prop) (t : Reset.Step α)
    (left mid : α → V) (jobs : α → List V) : Prop where
  assigned : Assigned pool jobs
  weight : ∀ x, t.w x = (jobs x).length
  stay : ∀ x, Cheap D η (left x) ⟨mid x, []⟩
  serve : ∀ x, Cheap D η (left x) ⟨mid (t.p x), jobs x⟩

/-- Every layer shares its right boundary with the next. Remove all local
designations from the pool before considering the next layer. -/
inductive Local (D : Directed V ℝ) (η : ℝ) :
    (V → Prop) → Reset.Tape α → (α → V) → (α → V) → Prop
  | nil {pool left} : Local D η pool [] left left
  | cons {pool t l left mid right jobs} :
      Layer D η pool t left mid jobs →
      Local D η (fun v => pool v ∧ ∀ i, v ∉ jobs i) l mid right →
      Local D η pool (t :: l) left right

theorem Layer.empty (h : Layer D η pool t left mid jobs)
    {x y : α} (move : y = x ∨ y = t.p x) : Cheap D η (left x) ⟨mid y, []⟩ := by
  rcases move with rfl | rfl
  · exact h.stay _
  · intro xs sub
    exact h.serve x xs (sub.trans (List.nil_sublist _))

variable [Fintype α]

/-- Assign each marked source to exactly one witnessing path. The map from
the chosen paths to marked sources is a bijection, even on fixed points. -/
theorem dispatch (h : Layer D η pool t left mid jobs) (m : Finset α)
    (move : ∀ i ∈ (Finset.univ : Finset α), d i = a i ∨ d i = t.p (a i))
    (mark : ∀ x ∈ m, ∃ i ∈ (Finset.univ : Finset α), a i = x ∧ d i = t.p x) :
    ∃ f : α → List V, Assigned pool f ∧
      (∀ i, ∀ v ∈ f i, v ∈ jobs (a i)) ∧
      (∀ i, Cheap D η (left (a i)) ⟨mid (d i), f i⟩) ∧
      (∑ i, ((f i).length : ℝ)) = ∑ x ∈ m, t.w x := by
  classical
  have witness (x : α) : ∃ i, x ∈ m → a i = x ∧ d i = t.p x := by
    by_cases hx : x ∈ m
    · obtain ⟨i, _, e⟩ := mark x hx
      exact ⟨i, fun _ => e⟩
    · exact ⟨x, fun he => False.elim (hx he)⟩
  let owner := fun x => Classical.choose (witness x)
  have ok : ∀ x ∈ m, a (owner x) = x ∧ d (owner x) = t.p x :=
    fun x => Classical.choose_spec (witness x)
  let chosen := fun i => a i ∈ m ∧ owner (a i) = i
  let f := fun i => if chosen i then jobs (a i) else []
  have mem (i : α) (v : V) (hv : v ∈ f i) : chosen i ∧ v ∈ jobs (a i) := by
    by_cases hc : chosen i
    · exact ⟨hc, by simpa [f, hc] using hv⟩
    · simp [f, hc] at hv
  refine ⟨f, ?_, fun i v hv => (mem i v hv).2, ?_, ?_⟩
  · constructor
    · exact fun i v hv => h.assigned.inside _ _ (mem i v hv).2
    · intro i
      unfold f
      split
      · exact h.assigned.nodup _
      · exact List.nodup_nil
    · intro i j v hi hj
      obtain ⟨⟨_, ei⟩, pi⟩ := mem i v hi
      obtain ⟨⟨_, ej⟩, pj⟩ := mem j v hj
      exact ei.symm.trans ((congrArg owner (h.assigned.unique _ _ _ pi pj)).trans ej)
  · intro i
    by_cases hc : chosen i
    · have e := (ok (a i) hc.1).2
      rw [hc.2] at e
      rw [e, show f i = jobs (a i) from if_pos hc]
      exact h.serve _
    · rw [show f i = [] from if_neg hc]
      exact h.empty (move i (Finset.mem_univ _))
  · calc
      _ = ∑ i : α with chosen i, t.w (a i) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hc : chosen i <;> simp [f, hc, h.weight]
      _ = ∑ x ∈ m, t.w x := by
        apply Finset.sum_bij (fun i _ => a i)
        · exact fun i hi => (show chosen i from (Finset.mem_filter.mp hi).2).1
        · intro i hi j hj he
          have ci : chosen i := (Finset.mem_filter.mp hi).2
          have cj : chosen j := (Finset.mem_filter.mp hj).2
          exact ci.2.symm.trans ((congrArg owner he).trans cj.2)
        · intro x hx
          have ax := (ok x hx).1
          refine ⟨owner x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ax⟩
          unfold chosen
          rw [ax]
          exact ⟨hx, rfl⟩
        · exact fun _ _ => rfl

/-- A joint walk with arbitrary initial and final label positions produces
one concrete list of steps per path. The exact reward counts designated
customers, and every path crosses exactly one step per layer. -/
theorem realize {r : ℝ} (h : Reset.Walk Finset.univ l a z r)
    (cert : Local D η pool l left right) :
    ∃ paths : α → List (Segments.Step V),
      (∀ i, Steps D η (left (a i)) (paths i) (right (z i))) ∧
      (∀ i, (paths i).length = l.length) ∧
      Assigned pool (fun i => selected (paths i)) ∧
      (∑ i, ((selected (paths i)).length : ℝ)) = r := by
  induction h generalizing left right pool with
  | @nil a z e =>
    cases cert
    refine ⟨fun _ => [], ?_, fun _ => rfl, ?_, by simp [selected]⟩
    · intro i
      rw [e i (Finset.mem_univ _)]
      exact .nil _
    · constructor <;> simp [selected]
  | @cons a d z t l r m _ mv mk tail ih =>
    cases cert with
    | @cons _ _ _ _ mid _ jobs layer rest =>
      obtain ⟨f, assigned, sub, cheap, sum⟩ := dispatch layer m mv mk
      obtain ⟨paths, steps, len, nd, score⟩ := ih rest
      let head : α → Segments.Step V := fun i => ⟨mid (d i), f i⟩
      refine ⟨fun i => head i :: paths i, fun i => .cons (cheap i) (steps i), ?_, ?_, ?_⟩
      · intro i
        simp [len]
      · have htail : Assigned (fun v => pool v ∧ ∀ i, v ∉ f i)
            (fun i => selected (paths i)) := by
          refine ⟨?_, nd.nodup, nd.unique⟩
          intro i v hv
          have ev := nd.inside i v hv
          exact ⟨ev.1, fun j hj => ev.2 (a j) (sub j v hj)⟩
        exact assigned.append htail
      · change (∑ i, ((f i ++ selected (paths i)).length : ℝ)) = _
        simp only [List.length_append, Nat.cast_add, Finset.sum_add_distrib, sum, score]

/-- Restoring a locally certified tape gives prescribed endpoints, with at
least the guaranteed reward, for one simultaneous assignment of customers. -/
theorem restore (cert : Local D η pool l left right) :
    ∃ paths : α → List (Segments.Step V),
      (∀ i, Steps D η (left i) (paths i) (right i)) ∧
      (∀ i, (paths i).length = l.length) ∧
      Assigned pool (fun i => selected (paths i)) ∧
      Reset.total Finset.univ l / 2 - 10 ^ Fintype.card α * Reset.peak Finset.univ l ≤
        ∑ i, ((selected (paths i)).length : ℝ) := by
  obtain ⟨r, w, er⟩ := Reset.restoration_fintype l
  obtain ⟨paths, steps, len, nd, score⟩ := realize w cert
  exact ⟨paths, steps, len, nd, by rw [score]; exact er⟩

/-- Adjacent restored intervals can be read as one track, with no new
connections needed at their common boundary. -/
theorem join {a b c : V} {u v : List (Segments.Step V)}
    (hu : Steps D η a u b) (hv : Steps D η b v c) : Steps D η a (u ++ v) c := by
  induction hu with
  | nil => exact hv
  | cons first _ ih => exact .cons first (ih hv)

theorem selected_join (u v : List (Segments.Step V)) :
    selected (u ++ v) = selected u ++ selected v := by simp [selected]

/-- The real length of a concatenation, in a supplied order. -/
private theorem length_sum {K : Type*} (f : K → List V) (xs : List K) :
    ((xs.flatMap f).length : ℝ) = (xs.map (fun k => ((f k).length : ℝ))).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.flatMap_cons, List.length_append, Nat.cast_add, ih, List.map_cons, List.sum_cons]

section Many
variable {I : Type*} [Fintype I] {q : I → ℕ}

/-- All pieces, indexed by interval/class and then by label within that class. -/
abbrev Piece {I : Type*} (q : I → ℕ) := Σ i, Fin (q i)

/-- Enumerating each piece once lets the global list follow any fixed order,
including one that interleaves pieces of different classes. -/
theorem flatten_length (f : Piece q → List V)
    {order : List (Piece q)} (nd : order.Nodup) (all : ∀ i, i ∈ order) :
    ((order.flatMap f).length : ℝ) = ∑ i, ∑ j, ((f ⟨i,j⟩).length : ℝ) := by
  classical
  have set_eq : order.toFinset =
      Finset.univ.sigma (fun i : I => (Finset.univ : Finset (Fin (q i)))) := by
    ext i
    simp [all]
  rw [length_sum, ← List.sum_toFinset _ nd, set_eq, Finset.sum_sigma]

/-- Concrete service across arbitrarily many class intervals. The disjoint pool
condition expresses that separate cells and classes use separate customers.
An order can be prescribed without knowing which customers later activate. -/
theorem many {l : ∀ i, Reset.Tape (Fin (q i))} {r : I → ℝ}
    {start finish : Piece q → V} {pools : I → V → Prop}
    (disjoint : ∀ i j v, pools i v → pools j v → i = j)
    (cert : ∀ i, Local D η (pools i) (l i) (fun x => start ⟨i,x⟩) (fun x => finish ⟨i,x⟩))
    (walks : ∀ i, Reset.Walk Finset.univ (l i) id id (r i)) :
    ∃ paths : Piece q → List (Segments.Step V),
      (∀ i, Steps D η (start i) (paths i) (finish i)) ∧
      (∀ i, (paths i).length = (l i.1).length) ∧
      (∀ i, ∀ v ∈ selected (paths i), pools i.1 v) ∧
      ∀ order : List (Piece q), order.Nodup → (∀ i, i ∈ order) →
        (order.flatMap fun i => selected (paths i)).Nodup ∧
        ((order.flatMap fun i => selected (paths i)).length : ℝ) = ∑ i, r i := by
  have each := fun i => realize (walks i) (cert i)
  let paths : Piece q → List (Segments.Step V) :=
    fun i => Classical.choose (each i.1) i.2
  have inside : ∀ i : Piece q, ∀ v ∈ selected (paths i), pools i.1 v :=
    fun i => (Classical.choose_spec (each i.1)).2.2.1.inside i.2
  refine ⟨paths, fun i => (Classical.choose_spec (each i.1)).1 i.2,
    fun i => (Classical.choose_spec (each i.1)).2.1 i.2, inside, ?_⟩
  intro order nd all
  have distinct : Assigned (fun v => ∃ i, pools i v)
      (fun i => selected (paths i)) := by
    refine ⟨fun i v hv => ⟨i.1, inside i v hv⟩,
      fun i => (Classical.choose_spec (each i.1)).2.2.1.nodup i.2, ?_⟩
    rintro ⟨i,x⟩ ⟨j,y⟩ v hx hy
    have eq : i = j := disjoint i j v (inside ⟨i,x⟩ v hx) (inside ⟨j,y⟩ v hy)
    subst j
    have e : x = y := (Classical.choose_spec (each i)).2.2.1.unique x y v hx hy
    rw [e]
  refine ⟨distinct.flatten nd, ?_⟩
  rw [flatten_length _ nd all]
  exact Finset.sum_congr rfl (fun i _ => (Classical.choose_spec (each i)).2.2.2)

/-- The rich-cell branch with actual customers. A path has the prescribed
endpoints and number of cells. Every chronological enumeration of its pieces
visits between Mg/8 and 20Mg distinct designated customers. -/
theorem rich {J R : Type*} [Fintype J] [Fintype R] [DecidableEq J] [DecidableEq R]
    {M N Q P g : ℝ} (hM : 0 ≤ M) (hN : 0 < N) (hQ : 0 ≤ Q)
    (hP : 0 ≤ P) (hg : 0 ≤ g) (interval : I → J) (region : J → R)
    (regions : (Fintype.card R : ℝ) ≤ 3 * M / N^2)
    (intervals : ∀ r, ((Finset.univ.filter fun j => region j = r).card : ℝ) ≤ 2*Q^2+1)
    (classes : ∀ j, ((Finset.univ.filter fun i => interval i = j).card : ℝ) ≤ Q)
    (scale : 960 * (2*Q^2+1) * Q * P ≤ N)
    (l : ∀ i, Reset.Tape (Fin (q i))) (small : ∀ i, (10:ℝ)^q i ≤ P)
    (step : ∀ i, ∀ t ∈ l i, (∑ x, t.w x) ≤ 10*N*g)
    (lower : 5*M*g/16 ≤ ∑ i, Reset.total Finset.univ (l i))
    (upper : (∑ i, Reset.total Finset.univ (l i)) ≤ 20*M*g)
    {start finish : Piece q → V} {pools : I → V → Prop}
    (disjoint : ∀ i j v, pools i v → pools j v → i = j)
    (cert : ∀ i, Local D η (pools i) (l i) (fun x => start ⟨i,x⟩) (fun x => finish ⟨i,x⟩)) :
    ∃ paths : Piece q → List (Segments.Step V),
      (∀ i, Steps D η (start i) (paths i) (finish i)) ∧
      (∀ i, (paths i).length = (l i.1).length) ∧
      (∀ i, ∀ v ∈ selected (paths i), pools i.1 v) ∧
      ∀ order : List (Piece q), order.Nodup → (∀ i, i ∈ order) →
        let batch := order.flatMap fun i => selected (paths i)
        batch.Nodup ∧ M*g/8 ≤ (batch.length : ℝ) ∧ (batch.length : ℝ) ≤ 20*M*g := by
  obtain ⟨r, walks, lo, hi⟩ := Assembly.rich_restoration hM hN hQ hP hg interval region
    regions intervals classes scale q l small step lower upper
  obtain ⟨paths, steps, len, inside, final⟩ := many disjoint cert walks
  refine ⟨paths, steps, len, inside, ?_⟩
  intro order nd all
  obtain ⟨unique, eq⟩ := final order nd all
  exact ⟨unique, lo.trans_eq eq.symm, eq.trans_le hi⟩

end Many
end Gap.Realize
