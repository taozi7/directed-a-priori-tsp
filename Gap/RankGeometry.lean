import Gap.Decomposition
import Gap.Tracks

/-!
# From stable ordinary cells to integral ranks

The class customer type is the class union from Section 6. The relation
on this type is obtained by restricting the endpoints of reachability in
the full local graph. We derive the simultaneous fit hypothesis from
the length bounds on actual track visits and coverage of the sample.
-/

namespace Gap.RankGeometry
open Gap.Tracks Gap.Ranks
open scoped Classical
noncomputable section

variable {I V : Type} {d : V → V → ℝ} {τ η : ℝ}

def domain (α : Type) [Fintype α] : Domain α :=
  ⟨Finset.univ.toList, Finset.univ.nodup_toList, by simp⟩

/-- Every ordered pair of occurrences in a short visit gives a short arc. -/
theorem ordered_short (md : Metric d) {a b : V} {xs : List V}
    (h : route d a xs b ≤ τ) :
    (a :: (xs ++ [b])).Pairwise (fun x y => d x y ≤ τ) := by
  induction xs generalizing a with
  | nil => simpa [route] using h
  | cons v vs ih =>
    rw [route] at h
    refine List.pairwise_cons.mpr ⟨?_, ih (a := v) (by linarith [md.nonneg a v])⟩
    intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · have hs := route_sublist md (List.singleton_sublist.mpr hm) a b
      rw [route, route, route] at hs
      linarith [md.nonneg x b]
    · have hx' : x = b := by simpa using hm
      subst x
      have hs := route_sublist md (List.nil_sublist (v :: vs)) a b
      rw [route, route] at hs
      exact hs.trans h

theorem local_trans {U : V → Prop} {e : V → V → Prop} {x y z : V}
    (p : Local U e x y) (q : Local U e y z) : Local U e x z := by
  induction q with
  | refl => exact p
  | step _ hz he ih => exact .step ih hz he

/-- A class is named by any one of its tracks. -/
structure Family (I V : Type) where
  cells : Nat → Tracks.Cell I V
  m : Nat
  j : Nat
  base : I
  stable : Stable (steps cells) m j
  ordinary : (cells j).ordinary

namespace Family
variable (F : Family I V)

abbrev c := F.cells F.j
abbrev member (i : I) := Same (steps F.cells) F.m F.j F.base i
abbrev Label := {i : I // F.member i ∧ F.c.visits i}
abbrev Customer := {x : V // classUnion F.cells F.m F.j F.base x}

def first (i : F.Label) : F.Customer :=
  ⟨F.c.first i.val, i.val, i.property.1, i.property.2,
    (F.c.endpoints _ i.property.2).1, F.c.diagonal _, (F.c.endpoints _ i.property.2).2.2⟩

def last (i : F.Label) : F.Customer :=
  ⟨F.c.last i.val, i.val, i.property.1, i.property.2,
    (F.c.endpoints _ i.property.2).2.1, (F.c.endpoints _ i.property.2).2.2, F.c.diagonal _⟩

theorem local_mem (v : F.Customer) : F.c.U v.val := by
  obtain ⟨i, _, h⟩ := v.property
  exact ⟨i, h⟩

variable [Fintype I] [Fintype V]

def cell : Ranks.Cell F.Label F.Customer where
  labels := domain F.Label
  customers := domain F.Customer
  R := fun x y => Local F.c.U F.c.short x.val y.val
  refl v := .refl (F.local_mem v)
  trans _ _ _ h₁ h₂ := local_trans h₁ h₂
  a := F.first
  b := F.last
  direct i := .step (.refl (F.local_mem (F.first i))) (F.local_mem (F.last i))
    (F.c.endpoints i.val i.property.2).2.2

theorem labels_bound :
    F.cell.labels.items.length ≤ Fintype.card {i : I // F.member i} := by
  change (Finset.univ : Finset F.Label).toList.length ≤ _
  rw [Finset.length_toList, Finset.card_univ]
  exact Fintype.card_le_of_injective (fun i : F.Label =>
    (⟨i.val, i.property.1⟩ : {i : I // F.member i})) (by
      intro i k h
      exact Subtype.ext (congrArg (fun a : {j : I // F.member j} => a.val) h))

/-- The visit list of each track contains the hits inside the cell, in
their order along the track. Empty visits require no distance condition. -/
def Sample (d : V → V → ℝ) (τ : ℝ) (X : V → Prop) : Prop :=
  ∃ visits : I → List V,
    (∀ i v, v ∈ visits i → F.c.visits i ∧ F.c.member v) ∧
    (∀ i, F.c.visits i → route d (F.c.first i) (visits i) (F.c.last i) ≤ τ) ∧
    ∀ v, F.c.member v → X v → ∃ i, v ∈ visits i

/-- The only threshold assumption needed in this direction is that a
pair of distance at most τ supplies a local arc. -/
theorem visits (md : Metric d) (short : ∀ x y, d x y ≤ τ → F.c.short x y)
    {X : V → Prop} (hs : F.Sample d τ X) : F.cell.Visits (fun v => X v.val) := by
  obtain ⟨w, hw, bound, cover⟩ := hs
  have pair (i : I) (hi : F.c.visits i) :
      (F.c.first i :: (w i ++ [F.c.last i])).Pairwise F.c.short :=
    (ordered_short md (bound i hi)).imp (fun {x y} => short x y)
  have cand (i : I) (v : V) (hv : v ∈ w i) : F.c.candidate i v := by
    obtain ⟨hi, hm⟩ := hw i v hv
    obtain ⟨ha, hb⟩ := List.pairwise_cons.mp (pair i hi)
    exact ⟨hi, hm, ha v (List.mem_append.mpr (.inl hv)),
      (List.pairwise_append.mp hb).2.2 _ hv _ (by simp)⟩
  have inside (i : F.Label) (v : V) (h : v ∈ w i.val) :
      classUnion F.cells F.m F.j F.base v := ⟨i.val, i.property.1, cand _ _ h⟩
  let hits (i : F.Label) : List F.Customer := (w i.val).attachWith _ (inside i)
  refine ⟨hits, ?_, ?_⟩
  · intro v hx
    obtain ⟨k, hk, hv⟩ := v.property
    obtain ⟨i, hi⟩ := cover _ hv.2.1 hx
    have h := cand i _ hi
    have same := overlap_same F.stable F.ordinary hv h
    let l : F.Label := ⟨i, (Same.equivalence _ _ _).trans hk same, h.1⟩
    exact ⟨l, (List.mem_attachWith (inside l) v).mpr hi⟩
  · intro i
    have hmap : (hits i).map Subtype.val = w i.val :=
      List.unattach_attachWith
    have hpair :
        (F.first i :: (hits i ++ [F.last i])).Pairwise
          (fun x y => F.c.short x.val y.val) := by
      apply List.pairwise_map.mp
      simpa only [List.map_cons, List.map_append, List.map_nil, hmap, first, last]
        using pair i.val i.property.2
    exact hpair.imp (fun {x y} h => Local.step (.refl (F.local_mem x)) (F.local_mem y) h)

variable {Z : ℕ → I → V}

omit [Fintype I] [Fintype V] in
theorem route_cost {a b : V} {xs : List V}
    (h : (a :: (xs ++ [b])).Pairwise (fun x y => d x y ≤ η)) :
    route d a xs b ≤ ((xs.length : ℝ) + 1) * η := by
  induction xs generalizing a with
  | nil => simpa [route] using h
  | cons v vs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    have step := h1 v (by simp)
    have rest := ih h2
    simp only [route, List.length_cons, Nat.cast_succ]
    linarith

/-- Each list of served customers specifies an actual boundary-to-boundary
walk. A route enters via the first point on its starting label and ends at
the boundary of its destination label. The last argument is their total cost. -/
inductive Realized (F : Family I V) (d : V → V → ℝ) (Z : ℕ → I → V) :
    List F.Label → List F.Label → List (List F.Customer) → ℝ → Prop
  | nil : Realized F d Z [] [] [] 0
  | cons {i k : F.Label} {s t : List F.Label} {vs : List F.Customer}
      {W : List (List F.Customer)} {cost : ℝ}
      (step : F.c.allowed i.val k.val) (rest : Realized F d Z s t W cost) :
      Realized F d Z (i :: s) (k :: t) (vs :: W)
        (route d (Z F.j i.val) (F.c.first i.val :: vs.map Subtype.val)
          (Z (F.j+1) k.val) + cost)

theorem realize (reg : Region F.cells F.m Z d τ η) (jm : F.j < F.m)
    {s t : List F.Label} {W : List (List F.Customer)}
    (h : F.cell.Connected F.cell.R s t W) :
    ∃ cost, F.Realized d Z s t W cost ∧
      cost ≤ (s.length : ℝ) * (τ + η) + W.flatten.length * η := by
  induction h with
  | nil => exact ⟨0, .nil, by simp⟩
  | @cons i k s t W vs step _ ih =>
    obtain ⟨cost, hr, hb⟩ := ih
    have link : F.c.allowed i.val k.val := by
      exact .inr ⟨F.ordinary, i.property.2, k.property.2,
        (List.pairwise_cons.mp step).1 (F.cell.b k) (by simp)⟩
    refine ⟨_, .cons link hr, ?_⟩
    have hs : (F.cell.a i :: (vs ++ [F.cell.b k])).Pairwise
        (fun x y => d x.val y.val ≤ η) :=
      step.imp (fun {_ _} h => reg.ordinary F.j jm F.ordinary _ _ h)
    have hmap : (F.c.first i.val :: (vs.map Subtype.val ++ [F.c.last k.val])).Pairwise
        (fun x y => d x y ≤ η) := by
      have hh := (List.pairwise_map (f := fun x : F.Customer => x.val)
        (R := fun x y => d x y ≤ η)).mpr hs
      simpa only [List.map_cons, List.map_append, List.map_nil] using hh
    have walk := route_cost hmap
    rw [List.length_map] at walk
    have enter := reg.enter F.j jm i.val i.property.2
    rw [reg.leave F.j jm k.val k.property.2, route]
    simp only [List.length_cons, List.flatten_cons, List.length_append,
      Nat.cast_succ, Nat.cast_add]
    linarith only [walk, enter, hb]

/-- One fixed certificate works for all samples meeting the geometric
visit conditions. The cost accounts only for the nonempty labels. Skipped
labels are fixed points and cost zero by the region's skip identity. -/
theorem integral_ranks (reg : Region F.cells F.m Z d τ η) (jm : F.j < F.m)
    (short : ∀ x y, d x y ≤ τ → F.c.short x y) :
    ∃ f p, ∃ (L : List ℤ) (u : List F.Label) (W : List (List F.Customer)) (cost : ℝ),
      F.cell.network.Optimal f ∧ u.Perm F.cell.labels.items ∧
      F.Realized d Z F.cell.labels.items u W cost ∧
      cost ≤ (F.cell.labels.items.length : ℝ) * (τ + η) + W.flatten.length * η ∧
      W.flatten.Nodup ∧ (W.flatten.length : ℤ) = F.cell.network.dot f Network.weight ∧
      L.Nodup ∧ F.cell.network.Covers p L ∧
      (∀ j, 0 ≤ F.cell.network.capacity p j ∧ F.cell.network.capacity p j ≤
        Fintype.card {i : I // F.member i}) ∧
      count F.cell.customers.items (F.cell.network.exceptional p) +
        total L (F.cell.network.capacity p) ≤ F.cell.network.dot f Network.weight ∧
      ∀ X, F.Sample d τ X → ∀ j,
        count F.cell.customers.items (fun v => X v.val ∧ F.cell.network.bin p j v)
          ≤ F.cell.network.capacity p j := by
  obtain ⟨f, p, L, u, W, hf, hu, _, _, hn, hw, hc, _, hL, hcov, _, hcap, _, hb, hfit⟩ :=
    F.cell.integral_routes
  obtain ⟨cost, hr, hcost⟩ := F.realize reg jm (hc _ (fun _ _ h => h))
  refine ⟨f, p, L, u, W.map Network.served, cost, hf, hu, hr, hcost, hn,
    hw, hL, hcov, ?_, hb, fun X h => hfit _ (F.visits reg.metric short h)⟩
  intro j
  exact ⟨(hcap j).1, (hcap j).2.trans (Int.ofNat_le.mpr F.labels_bound)⟩

end Family
end
end Gap.RankGeometry
