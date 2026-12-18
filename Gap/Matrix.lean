import Gap.Board
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows Gap.Target.Input
namespace Layout
variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k t : ℝ}
  {g N : ℕ} {b : ℕ → ℕ} {c : Cells I s b N} {rs : List (List ℕ)}

private theorem splitAt (f : ℕ → ℕ) (xs : List ℕ) (h : Tracks.ordered f xs) (n : ℕ) :
    xs.filter (fun x => decide (f x < n)) ++ xs.filter (fun x => decide (f x = n)) =
      xs.filter (fun x => decide (f x < n+1)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    rcases lt_trichotomy (f x) n with a|a|a
    · simp [a,a.ne,show f x < n+1 by omega,ih ht]
    · have hempty : xs.filter (fun y => decide (f y < n)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        exact fun h' => not_lt.mpr (a ▸ hh y hy) (of_decide_eq_true h')
      have hi := ih ht
      rw [hempty,List.nil_append] at hi
      simp [a,hempty,hi]
    · simp [a.ne',show ¬ f x < n by omega,show ¬ f x < n+1 by omega,ih ht]

private theorem flatRange (f : ℕ → ℕ) (xs : List ℕ) (h : Tracks.ordered f xs) (n : ℕ) :
    (List.range n).flatMap (fun i => xs.filter (fun x => decide (f x = i))) =
      xs.filter (fun x => decide (f x < n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, splitAt f xs h n]

private theorem blocks {α : Type} (p : ℕ → List α) (B N : ℕ) :
    (List.finRange B).flatMap (fun a => (List.range N).flatMap (fun j => p (a.val*N+j))) =
      (List.range (B*N)).flatMap p := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.finRange_succ_last,List.flatMap_append,List.flatMap_singleton,List.flatMap_map,
      Nat.succ_mul,List.range_add,List.flatMap_append,List.flatMap_map]
    exact congrArg (fun l => l ++ (List.range N).flatMap (fun j => p (B*N+j))) ih

private theorem row (rs : List (List ℕ)) :
    (List.finRange rs.length).flatMap rs.get = rs.flatten := by
  rw [List.flatMap_def, ← List.ofFn_eq_map, List.ofFn_get]

private def lift (s : List ℕ) (xs : List ℕ) : List (Customer s) :=
  xs.filterMap (fun x => if h : x ∈ s.toFinset then some ⟨x,h⟩ else none)

private theorem unlift {xs : List ℕ} (h : xs ⊆ s) :
    (lift s xs).map Subtype.val = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.cons_subset.mp h
    have hv := List.mem_toFinset.mpr hx
    rw [show lift s (x :: xs) = (⟨x,hv⟩ : Customer s) :: lift s xs from by simp only [lift,List.filterMap_cons,dif_pos hv]]
    rw [List.map_cons, ih hxs]

def slice (s : List ℕ) (f : ℕ → ℕ) (xs : List ℕ) (j : ℕ) : List (Customer s) :=
  lift s (xs.filter (fun v => decide (f v = j)))

private theorem projected {f : ℕ → ℕ} {xs : List ℕ} (h : xs ⊆ s) (j : ℕ) :
    (slice s f xs j).map Subtype.val = xs.filter (fun v => decide (f v = j)) :=
  unlift (List.filter_sublist.subset.trans h)

private theorem unpack (runs : Runs c o w (mass I.p s) rs)
    (i : Fin rs.length) : rs.get i ⊆ s := by
  intro v hv
  have hmem : v ∈ rs.flatten := List.mem_flatten.mpr ⟨_,rs.get_mem i,hv⟩
  exact ((c.mem_iff _ _).mp (runs.in_cell v hmem).1).1

private theorem veq (runs : Runs c o w (mass I.p s) rs) (j : ℕ) :
    (((List.finRange rs.length).flatMap
      (fun i => slice s c.index (rs.get i) j)).map Subtype.val) =
      rs.flatten.filter (fun v => decide (c.index v = j)) := by
  rw [List.map_flatMap, ← row rs, List.filter_flatMap]
  exact List.flatMap_congr fun i _ => projected (unpack runs i) j

theorem recover (runs : Runs c o w (mass I.p s) rs) {B : ℕ}
    (hb : ∀ v ∈ rs.flatten, c.index v < B*N) :
    (((List.finRange rs.length).flatMap fun i =>
      (List.finRange B).flatMap fun a =>
        (List.range N).flatMap (fun j => slice s c.index (rs.get i) (a.val*N+j))).map
          Subtype.val) = rs.flatten := by
  rw [List.map_flatMap]
  refine Eq.trans ?_ (row rs)
  apply List.flatMap_congr
  intro i _
  rw [blocks (slice s c.index (rs.get i)) B N,List.map_flatMap]
  have he := (runs.order _ (rs.get_mem i)).2
  refine Eq.trans (List.flatMap_congr (fun j _ => projected (f := c.index) (unpack runs i) j)) ?_
  rw [flatRange c.index _ he]
  apply List.filter_eq_self.mpr
  intro v hv
  exact decide_eq_true (hb v (List.mem_flatten.mpr ⟨_,rs.get_mem i,hv⟩))

theorem exactly (runs : Runs c o w (mass I.p s) rs) (j : ℕ) (v : Customer s) :
    (∃ i : Fin rs.length, v ∈ slice s c.index (rs.get i) j) ↔
      v.val ∈ c.cell j ∧ v.val ∈ w := by
  have he : v.val ∈ rs.flatten.filter (fun x => decide (c.index x = j)) ↔
      v.val ∈ c.cell j ∧ v.val ∈ w := by
    rw [List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨hv,hj⟩
      rw [← hj]
      exact runs.in_cell _ hv
    · rintro ⟨hv,hw⟩
      exact ⟨runs.contains j _ hv hw, ((c.mem_iff j _).mp hv).2.2⟩
  rw [← he, ← veq runs, List.mem_map]
  constructor
  · rintro ⟨i,hv⟩
    exact ⟨v, List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hv⟩,rfl⟩
  · rintro ⟨u,hu,heq⟩
    have eq : u = v := Subtype.ext heq
    subst u
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hu
    exact ⟨i,hi⟩

theorem cap {h : Input I o s T L k g} (ok : Good h c t w)
    (runs : Runs c o w (mass I.p s) rs) (j : ℕ) :
    (∑ i : Fin rs.length, (slice s c.index (rs.get i) j).length) ≤ 4*N := by
  let xs := rs.flatten.filter (fun x => decide (c.index x = j))
  have he : xs.length = ∑ i : Fin rs.length, (slice s c.index (rs.get i) j).length := by
    have hh := congrArg List.length (veq runs j)
    rw [List.length_map, List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange _),
      List.toFinset_finRange] at hh
    exact hh.symm
  rw [← he, ← List.toFinset_card_of_nodup (runs.nd.filter _)]
  have sub : xs.toFinset ⊆ (c.cell j).filter (fun v => v ∈ w) := by
    intro v hv
    obtain ⟨hv,hj⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
    rw [← of_decide_eq_true hj]
    exact Finset.mem_filter.mpr (runs.in_cell v hv)
  refine (Finset.card_le_card sub).trans ?_
  by_cases hj : j ∈ c.used
  · exact ok.cell_cap j hj
  · have he : c.cell j = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (fun h => hj ((c.used_iff _).mpr h))
    simp [he]

/-- The discard and window estimates give enough slack to round up to
a full last region of N cells. -/
theorem margin (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t) :
    (N:ℝ)^2 ≤ mass I.p s := by
  have hk : 0 < k := by linarith [h.large,h.lower]
  have hg : 0 < (g:ℝ) := Nat.cast_pos.mpr h.positive
  have hw := sc.window
  rw [mul_comm t] at hw
  have hd := (mul_le_mul_of_nonneg_right sc.discard
    (by positivity : 0 ≤ (g:ℝ)*(1/k))).trans hw
  rw [mul_one_div, ← mul_div_assoc,div_le_iff₀ hk,one_mul] at hd
  have hk' : k ≤ k*L := le_mul_of_one_le_right hk.le (by linarith)
  have hm := hd.trans (hk'.trans (service_ratio h hl))
  apply le_of_mul_le_mul_right _ hg
  linarith only [hm, mul_nonneg (sq_nonneg (N:ℝ)) hg.le]

private theorem region_count (hN : 0 < N) (c : Cells I s b N)
    (hm : (N:ℝ)^2 ≤ mass I.p s) :
    ∃ B : ℕ, 1 ≤ B ∧ (B:ℝ)*N ≤ 2*mass I.p s / N ∧
      ∀ i ∈ c.used, i < B*N := by
  let U := insert 0 c.used
  have hu : U.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let m := U.max' hu
  have htop : (m:ℝ)*N ≤ mass I.p s := by
    have hmem : m ∈ U := U.max'_mem hu
    rcases Finset.mem_insert.mp hmem with hzero|h
    · rw [hzero, Nat.cast_zero, zero_mul]
      exact mass_nonneg I.pos s
    · exact c.span_bound m h
  refine ⟨m/N + 1, Nat.succ_pos _, ?_, ?_⟩
  · have h₁ : ((m/N:ℕ):ℝ)*N ≤ m := by exact_mod_cast Nat.div_mul_le_self m N
    rw [le_div_iff₀ (Nat.cast_pos.mpr hN),Nat.cast_add,Nat.cast_one]
    linarith only [htop,hm,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) N)]
  · intro i hi
    have h₁ : i ≤ m := U.le_max' i (Finset.mem_insert_of_mem hi)
    rw [Nat.succ_mul,Nat.mul_comm (m/N)]
    have h₂ := Nat.mod_add_div m N
    have h₃ := Nat.mod_lt m hN
    omega

end Layout

variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k t : ℝ}
  {g N : ℕ} {b : ℕ → ℕ} {c : Cells I s b N} {rs : List (List ℕ)}

/-- A rectangular representation preserving every visit and its order.
Empty entries pad the final region and cells missed by a particular run. -/
theorem matrix (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t)
    (ok : Good h c t w) (runs : Runs c o w (mass I.p s) rs) :
    ∃ (r B : ℕ) (X : GridData s r B), Board c w rs X := by
  have hn : 0 < N := lt_of_lt_of_le (by decide) sc.large
  have hm := Layout.margin h hl sc
  have hr : 1 ≤ rs.length := by
    apply List.length_pos_iff.mpr
    intro he
    have hp := runs.many
    rw [he,List.flatten_nil,List.length_nil,Nat.cast_zero] at hp
    have hn' : (0:ℝ) < N := Nat.cast_pos.mpr hn
    linarith only [hp,hm,pow_pos hn' 2]
  obtain ⟨B,hB,hsize,hcover⟩ := Layout.region_count hn c hm
  let X : GridData s rs.length B :=
    fun i a j => Layout.slice s c.index (rs.get i) (a.val*N+j)
  refine ⟨rs.length, B, X, hr, runs.size, hB, hsize, ?_, ?_, ?_⟩
  · exact Layout.recover runs (fun v hv => hcover _ ((c.used_iff _).mpr
      ⟨v,(runs.in_cell v hv).1⟩))
  · intro a j _ v
    exact Layout.exactly runs _ v
  · intro a j _
    exact Layout.cap ok runs _

end Gap.Target
end
