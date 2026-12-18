import Gap.RankGeometry
import Gap.Occupancy

/-!
# Rank bins as occupancy descriptions

This module exports the single-class statement in the finite-set notation
of Section 7.2. Its exceptional set and bins live on the original customer
space, so they can be evaluated under the same sampling law.
-/

namespace Gap.RankGeometry.Family
open Gap.Ranks Gap.Occupancy Finset
open scoped Classical
noncomputable section

variable {I V Ω α : Type} [Fintype I] [Fintype V] [DecidableEq V]

private theorem sum_cast_int (s : Finset α) (f : α → ℤ) :
    ((∑ i ∈ s, f i : ℤ) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h, sum_insert h, Int.cast_add, ih]

private theorem sum_cast_nat (s : Finset α) (f : α → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : ℤ) = ∑ i ∈ s, (f i : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h, sum_insert h, Nat.cast_add, ih]

variable (F : Family I V)

abbrev Potential := Vertex F.Label F.Customer → ℤ

def subset (P : F.Customer → Prop) : Finset V :=
  (F.cell.customers.items.toFinset.filter P).image Subtype.val

theorem mem_subset {P : F.Customer → Prop} {v : V} :
    v ∈ F.subset P ↔ ∃ w : F.Customer, P w ∧ w.val = v := by
  simp [subset, F.cell.customers.full]

theorem subset_card (P : F.Customer → Prop) :
    ((F.subset P).card : ℤ) = Ranks.count F.cell.customers.items P := by
  unfold subset Ranks.count total
  rw [card_image_of_injective _ Subtype.val_injective, card_eq_sum_ones,
    sum_cast_nat, sum_filter, ← List.sum_toFinset _ F.cell.customers.unique]
  simp [ind]

theorem subset_hits (P : F.Customer → Prop) (M : Law V Ω) (ω : Ω) :
    (M.hits (F.subset P) ω : ℤ) =
      Ranks.count F.cell.customers.items (fun v => M.X v.val ω = true ∧ P v) := by
  unfold Law.hits subset Ranks.count total
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he), sum_cast_nat, sum_filter,
    ← List.sum_toFinset _ F.cell.customers.unique]
  apply sum_congr rfl
  intro v _
  by_cases h : P v <;> simp [ind, h]

def description (p : F.Potential) (L : List ℤ) : Description ℤ V where
  Z := F.subset (F.cell.network.exceptional p)
  bins := L.toFinset
  U := fun j => F.subset (F.cell.network.bin p j)
  c := fun j => (F.cell.network.capacity p j).toNat
  disjoint := by
    intro j _ k _ hne
    apply Finset.disjoint_left.mpr
    intro v hj hk
    obtain ⟨x, hx, rfl⟩ := F.mem_subset.mp hj
    obtain ⟨y, hy, he⟩ := F.mem_subset.mp hk
    have hxy : y = x := Subtype.ext he
    subst y
    exact hne (hx.2.symm.trans hy.2)

theorem description_cost (p : F.Potential) (L : List ℤ) (hl : L.Nodup) :
    (F.description p L).cost =
      ((Ranks.count F.cell.customers.items (F.cell.network.exceptional p) +
        total L (F.cell.network.capacity p) : ℤ) : ℝ) := by
  unfold Description.cost description
  dsimp only
  rw [Int.cast_add, ← subset_card, Int.cast_natCast]
  congr 1
  unfold total
  rw [← List.sum_toFinset _ hl, sum_cast_int]
  apply sum_congr rfl
  intro j _
  have hn := (F.cell.network.capacity_bounds p j).1
  rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hn]

theorem description_customers {p : F.Potential} {L : List ℤ}
    (hc : F.cell.network.Covers p L) (v : V) :
    v ∈ (F.description p L).customers ↔ Tracks.classUnion F.cells F.m F.j F.base v := by
  unfold Description.customers description
  simp only [mem_union, mem_biUnion, mem_subset, List.mem_toFinset]
  constructor
  · rintro (⟨w, _, rfl⟩ | ⟨j, _, w, _, rfl⟩) <;> exact w.property
  · intro hv
    let w : F.Customer := ⟨v, hv⟩
    rcases F.cell.network.partition p hc w with h | h
    · exact .inl ⟨w, h.1, rfl⟩
    · obtain ⟨j, hj, hb, _⟩ := h.2
      exact .inr ⟨j, hj, w, hb, rfl⟩

theorem description_fit (p : F.Potential) (L : List ℤ) (M : Law V Ω) (ω : Ω)
    (h : ∀ j, Ranks.count F.cell.customers.items
      (fun v => M.X v.val ω = true ∧ F.cell.network.bin p j v) ≤ F.cell.network.capacity p j) :
    M.fit (F.description p L).U (F.description p L).c (F.description p L).bins ω := by
  intro j _
  change M.hits (F.subset (F.cell.network.bin p j)) ω ≤ (F.cell.network.capacity p j).toNat
  have hh := F.subset_hits (F.cell.network.bin p j) M ω
  have := h j
  omega

/-- The optimal reward as a real number. -/
def value : ℝ :=
  ((F.cell.network.dot (Classical.choose F.cell.network.optimal_exists)
    Network.weight : ℤ) : ℝ)

omit [DecidableEq V] in
theorem value_eq {f} (hf : F.cell.network.Optimal f) :
    F.value = ((F.cell.network.dot f Network.weight : ℤ) : ℝ) := by
  have h := Classical.choose_spec F.cell.network.optimal_exists
  exact congrArg (fun x : ℤ => (x : ℝ)) (le_antisymm (hf.2 _ h.1) (h.2 _ hf.1))

/-- A description that can be fixed before the sampling law is considered. -/
structure Certified (D : Description ℤ V) : Prop where
  customers : ∀ v, v ∈ D.customers ↔ Tracks.classUnion F.cells F.m F.j F.base v
  budget : D.cost ≤ F.value
  cap : ∀ j, D.c j ≤ Fintype.card {i : I // F.member i}
  fit : ∀ (Ω : Type) (M : Law V Ω) (ω : Ω) (d : V → V → ℝ) (τ : ℝ),
    Tracks.Metric d → (∀ x y, d x y ≤ τ → F.c.short x y) →
    F.Sample d τ (fun v => M.X v ω = true) → M.fit D.U D.c D.bins ω

theorem certified_exists : ∃ D, F.Certified D := by
  obtain ⟨f, p, L, hf, hp, hL, hc, _, hcap, _, hb, hfit⟩ :=
    F.cell.network.integral_ranks
  refine ⟨F.description p L, F.description_customers hc, ?_, ?_, ?_⟩
  · rw [F.description_cost p L hL, F.value_eq hf]
    exact Int.cast_le.mpr hb
  · intro j
    exact Int.toNat_le.mpr ((hcap j).2.trans (Int.ofNat_le.mpr F.labels_bound))
  · intro Ω M ω d τ md short hs
    exact F.description_fit p L M ω
      (hfit _ (F.cell.represented (F.visits md short hs)))

def rebase (i : I) : Family I V := {F with base := i}

def covered (S : Finset I) : Finset V :=
  Finset.univ.filter (fun v => ∃ i ∈ S, Tracks.classUnion F.cells F.m F.j i v)

abbrev Bins (I : Type) := Σ _ : I, ℤ

private theorem cast_sum_real (s : Finset α) (f : α → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h, sum_insert h, Nat.cast_add, ih]

/-- One representative of each selected class. The size bound applies to
the whole class including its skipped labels. -/
def Representatives (S : Finset I) (K : ℕ) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Tracks.Same (Tracks.steps F.cells) F.m F.j i j) ∧
  ∀ i ∈ S, Fintype.card {j : I // (F.rebase i).member j} ≤ K

/-- Equation (joint), with explicit disjointness of all bins and
simultaneous feasibility for every sample. -/
theorem pooled {S : Finset I} {K : ℕ} (h : F.Representatives S K) :
    ∃ D : Description (Bins I) V, D.customers = F.covered S ∧
      D.cost ≤ ∑ i ∈ S, (F.rebase i).value ∧
      (∀ j ∈ D.bins, D.c j ≤ K) ∧
      ∀ (Ω : Type) (M : Law V Ω) (ω : Ω) (d : V → V → ℝ) (τ : ℝ),
        Tracks.Metric d → (∀ x y, d x y ≤ τ → F.c.short x y) →
        F.Sample d τ (fun v => M.X v ω = true) → M.fit D.U D.c D.bins ω := by
  let D (i : I) := Classical.choose (F.rebase i).certified_exists
  have hd (i : I) : (F.rebase i).Certified (D i) :=
    Classical.choose_spec (F.rebase i).certified_exists
  have hdif (i : I) (hi : i ∈ S) (k : I) (hk : k ∈ S) (hneq : i ≠ k) :
      Disjoint (D i).customers (D k).customers := by
    apply disjoint_left.mpr
    intro v hv hu
    exact Tracks.disjoint_class_unions F.stable F.ordinary (h.1 i hi k hk hneq)
      (((hd i).customers v).mp hv) (((hd k).customers v).mp hu)
  let bins : Finset (Bins I) := S.sigma (fun i => (D i).bins)
  let U (j : Bins I) := (D j.1).U j.2
  have hb : Set.PairwiseDisjoint (↑bins) U := by
    rintro ⟨i, j⟩ hj ⟨k, l⟩ hl hne
    obtain ⟨hi, hj⟩ := mem_sigma.mp hj
    obtain ⟨hk, hl⟩ := mem_sigma.mp hl
    by_cases he : i = k
    · subst k
      exact (D i).disjoint hj hl (fun h => hne (by change j = l at h; rw [h]))
    · apply disjoint_left.mpr
      intro v hv hu
      exact disjoint_left.mp (hdif i hi k hk he)
        (mem_union.mpr (.inr (mem_biUnion.mpr ⟨j, hj, hv⟩)))
        (mem_union.mpr (.inr (mem_biUnion.mpr ⟨l, hl, hu⟩)))
  let desc : Description (Bins I) V := ⟨S.biUnion (fun i => (D i).Z), bins,
    U, fun j => (D j.1).c j.2, hb⟩
  refine ⟨desc, ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [covered, mem_filter, mem_univ, true_and]
    constructor
    · intro hv
      rcases mem_union.mp hv with hz | hu
      · obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hz
        exact ⟨i, hi, ((hd i).customers v).mp (mem_union.mpr (.inl hzi))⟩
      · obtain ⟨⟨i, j⟩, hj, hvj⟩ := mem_biUnion.mp hu
        obtain ⟨hi, hj⟩ := mem_sigma.mp hj
        exact ⟨i, hi, ((hd i).customers v).mp
          (mem_union.mpr (.inr (mem_biUnion.mpr ⟨j, hj, hvj⟩)))⟩
    · rintro ⟨i, hi, hv⟩
      rcases mem_union.mp (((hd i).customers v).mpr hv) with hz | hu
      · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨i, hi, hz⟩))
      · obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hu
        exact mem_union.mpr (.inr (mem_biUnion.mpr
          ⟨⟨i, j⟩, mem_sigma.mpr ⟨hi, hj⟩, hvj⟩))
  · have hz : Set.PairwiseDisjoint (↑S) (fun i => (D i).Z) := by
      intro i hi k hk he
      exact Disjoint.mono (fun _ hv => mem_union.mpr (.inl hv))
        (fun _ hv => mem_union.mpr (.inl hv)) (hdif i hi k hk he)
    apply le_trans _ (sum_le_sum (s := S) (fun i _ => (hd i).budget))
    simp only [Description.cost, desc, bins, card_biUnion hz, cast_sum_real,
      sum_sigma, sum_add_distrib]
    exact le_rfl
  · rintro ⟨i, j⟩ hj
    exact ((hd i).cap j).trans (h.2 i (mem_sigma.mp hj).1)
  · intro Ω M ω d τ md short hs
    rintro ⟨i, j⟩ hj
    exact (hd i).fit Ω M ω d τ md short hs j (mem_sigma.mp hj).2

/-- For one fixed selection of small classes, a sample that is both
represented and too large belongs to the unconditional joint event. -/
theorem poor_cell (M : Law V Ω) (u : Parameters) {S : Finset I}
    {d : V → V → ℝ} {τ : ℝ} (md : Tracks.Metric d)
    (short : ∀ x y, d x y ≤ τ → F.c.short x y)
    (hs : F.Representatives S u.C)
    (atom : ∀ v ∈ F.covered S, 10000000*u.g * M.p v ≤ 1)
    (poor : (∑ i ∈ S, (F.rebase i).value) < 10*u.N*u.g) :
    M.P (fun ω => F.Sample d τ (fun v => M.X v ω = true) ∧
      u.N / 100 < M.hits (F.covered S) ω) ≤
      u.scale.ε + u.scale.ε + (1 - u.scale.δ) ^ u.scale.B := by
  obtain ⟨D, hcov, hb, hcap, hfit⟩ := F.pooled hs
  have hp := M.poor_of_cost u D (by rw [hcov]; exact atom) (hb.trans_lt poor) hcap
  apply le_trans _ (M.joint_bound u.scale D hp)
  apply M.mono
  intro ω h
  exact M.joint_of_hits u D ω (hfit Ω M ω d τ md short h.1) (by rw [hcov]; exact h.2)

/-- A family of valid fixed descriptions, indexed by a subset of the
manuscript's codes. Codes that are invalid or not poor can be omitted.
No description depends on the realized outcome. -/
theorem coded_occupancy {n Q : ℕ} (M : Law V Ω) (u : Parameters)
    (codes : Finset (Coding.Code n Q)) (B : ↥codes → Family I V) (S : ↥codes → Finset I)
    {d : V → V → ℝ} {τ : ℝ} (md : Tracks.Metric d)
    (short : ∀ i x y, d x y ≤ τ → (B i).c.short x y)
    (hs : ∀ i, (B i).Representatives (S i) u.C)
    (atom : ∀ i, ∀ v ∈ (B i).covered (S i), 10000000*u.g * M.p v ≤ 1)
    (poor : ∀ i, (∑ k ∈ S i, ((B i).rebase k).value) < 10*u.N*u.g)
    (m : ℕ) (size : 2^m * Coding.count n Q * 3 ≤ 2^u.j) :
    2 ^ m * M.P (fun ω => ∃ i, (B i).Sample d τ (fun v => M.X v ω = true) ∧
      u.N / 100 < M.hits ((B i).covered (S i)) ω) ≤ 1 := by
  let D (i : ↥codes) := Classical.choose ((B i).pooled (hs i))
  have hc (i : ↥codes) : (D i).customers = (B i).covered (S i) :=
    (Classical.choose_spec ((B i).pooled (hs i))).1
  let empty : Description (Bins I) V := ⟨∅, ∅, fun _ => ∅, fun _ => 0, by simp⟩
  let desc (j : Coding.Code n Q) : Description (Bins I) V :=
    if h : j ∈ codes then D ⟨j,h⟩ else empty
  have hd (j) (hj : j ∈ codes) : desc j = D ⟨j, hj⟩ := dif_pos hj
  apply M.manuscript u codes desc _ _ _ _ _ m size
  · intro j hj
    rw [hd j hj, hc]
    exact atom _
  · intro j hj
    rw [hd j hj]
    exact (Classical.choose_spec ((B ⟨j,hj⟩).pooled (hs _))).2.1.trans_lt (poor _)
  · intro j hj
    rw [hd j hj]
    exact (Classical.choose_spec ((B ⟨j,hj⟩).pooled (hs _))).2.2.1
  · intro ω hω
    obtain ⟨i, hrep, hmany⟩ := hω
    refine ⟨i.val, i.property, ?_⟩
    rw [hd i.val i.property, hc]
    exact ⟨(Classical.choose_spec ((B i).pooled (hs i))).2.2.2 Ω M ω d τ md
      (short i) hrep, hmany⟩

end
end Gap.RankGeometry.Family
