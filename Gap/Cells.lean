import Gap.Geometry
import Gap.Partition

/-!
# Fixed heavy blocks and ordered light cells

Index a light block by the integer part of the mass preceding it, in
units of N. A single block can extend less than N past its allotted
interval. Thus a cell weighs less than 2N even with zero-weight customers.
No sample or tour enters the construction.
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows Finset

def blockMass (I : Instance ℕ) (s : List ℕ) (b : ℕ → ℕ) (j : ℕ) : ℝ :=
  ∑ v ∈ s.toFinset.filter (fun v => b v = j), I.p v

structure Cells (I : Instance ℕ) (s : List ℕ) (b : ℕ → ℕ) (N : ℕ) where
  heavy : Finset ℕ
  index : ℕ → ℕ
  used : Finset ℕ
  cell : ℕ → Finset ℕ
  heavy_bound : (heavy.card:ℝ)*N ≤ mass I.p s
  cell_bound : ∀ i, (∑ v ∈ cell i, I.p v) ≤ 2*N
  mem_iff : ∀ i v, v ∈ cell i ↔ v ∈ s ∧ b v ∉ heavy ∧ index v = i
  used_iff : ∀ i, i ∈ used ↔ (cell i).Nonempty
  mono : ∀ x y, b x ≤ b y → index x ≤ index y
  size : used.card ≤ I.vertices.length
  count : (used.card:ℝ)*N ≤ mass I.p s + N
  bounded : ∀ i ∈ used, i < I.vertices.length
  span_bound : ∀ i ∈ used, (i:ℝ)*N ≤ mass I.p s
  heavy_iff : ∀ j, j ∈ heavy ↔ (N:ℝ) ≤ blockMass I s b j

variable {I : Instance ℕ} {s : List ℕ} {N : ℕ} {b : ℕ → ℕ}

theorem Cells.same (c : Cells I s b N) {x y : ℕ} (h : b x = b y) :
    c.index x = c.index y :=
  le_antisymm (c.mono x y h.le) (c.mono y x h.ge)

theorem Cells.light (c : Cells I s b N) {v : ℕ} (hv : v ∈ s) (hl : b v ∉ c.heavy) :
    v ∈ c.cell (c.index v) := (c.mem_iff _ _).mpr ⟨hv,hl,rfl⟩

theorem Cells.used_light (c : Cells I s b N) {v : ℕ} (hv : v ∈ s)
    (hl : b v ∉ c.heavy) : c.index v ∈ c.used :=
  (c.used_iff _).mpr ⟨v,c.light hv hl⟩

private theorem enum_mass (I : Instance ℕ) (s : List ℕ) (hs : s.Nodup) :
    (∑ v ∈ s.toFinset, I.p v) = mass I.p s := by
  rw [List.sum_toFinset I.p hs]
  clear hs
  induction s with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih]

private theorem heavy_set (I : Instance ℕ) (s : List ℕ) (hd : s.Nodup)
    (b : ℕ → ℕ) (hb : ∀ v ∈ s.toFinset, b v < s.toFinset.card)
    (hN : 0 < N) : ∃ heavy : Finset ℕ,
      (heavy.card:ℝ)*N ≤ mass I.p s ∧
      ∀ j, j ∈ heavy ↔ (N:ℝ) ≤ blockMass I s b j := by
  let B := range s.toFinset.card
  let H := B.filter (fun j => (N:ℝ) ≤ blockMass I s b j)
  have hmap : ∀ v ∈ s.toFinset, b v ∈ B := fun v hv => mem_range.mpr (hb v hv)
  have hm : (∑ j ∈ B, blockMass I s b j) = mass I.p s :=
    (sum_fiberwise_of_maps_to hmap I.p).trans (enum_mass I s hd)
  refine ⟨H, ?_, ?_⟩
  · calc
      (H.card:ℝ)*N = ∑ _ ∈ H, (N:ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ H, blockMass I s b j :=
        sum_le_sum (fun _ hj => (mem_filter.mp hj).2)
      _ ≤ ∑ j ∈ B, blockMass I s b j :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => sum_nonneg (fun v _ => I.pos v))
      _ = _ := hm
  · intro j
    refine ⟨fun hj => (mem_filter.mp hj).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
    by_contra hn
    have he : s.toFinset.filter (fun v => b v = j) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨v,hv⟩
      obtain ⟨hv,he⟩ := mem_filter.mp hv
      exact hn (he ▸ hmap v hv)
    simp only [blockMass,he,sum_empty] at h
    exact (not_lt.mpr h) (Nat.cast_pos.mpr hN)

private theorem quantize {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hx' : x ≤ n)
    (hN : 0 < N) :
    ∃ i : ℕ, (i:ℝ)*N ≤ x ∧ x < ((i:ℝ)+1)*N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hex : ∃ j : ℕ, x < ((j:ℝ)+1)*N :=
    ⟨n, lt_of_lt_of_le (by linarith : x < (n:ℝ)+1)
      (le_mul_of_one_le_right (by positivity) hn)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h : Nat.find hex = 0
  · rw [h, Nat.cast_zero, zero_mul]; exact hx
  have hh := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at hh
  exact le_of_not_gt hh

private def beforeBlock (A : Finset ℕ) (b : ℕ → ℕ) (x : ℕ) :=
  A.filter (fun y => b y < b x)

private theorem before_mono (I : Instance ℕ) {A : Finset ℕ} {x y : ℕ} (h : b x ≤ b y) :
    (∑ v ∈ beforeBlock A b x, I.p v) ≤ ∑ v ∈ beforeBlock A b y, I.p v := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun v _ _ => I.pos v)
  intro v hv
  have hh := mem_filter.mp hv
  exact mem_filter.mpr ⟨hh.1,lt_of_lt_of_le hh.2 h⟩

/-- All customers in a common cell lie between the first and last
blocks of that cell. Only the last block can cross the next mass level. -/
private theorem price_cell (I : Instance ℕ) (s : List ℕ) (b : ℕ → ℕ)
    (A : Finset ℕ) (ha : A ⊆ s.toFinset) (hl : ∀ v ∈ A, blockMass I s b (b v) < N)
    (f : ℕ → ℕ)
    (hlo : ∀ x, (f x:ℝ)*N ≤ ∑ v ∈ beforeBlock A b x, I.p v)
    (hhi : ∀ x, (∑ v ∈ beforeBlock A b x, I.p v) < ((f x:ℝ)+1)*N)
    (i : ℕ) : (∑ v ∈ A.filter (fun v => f v = i), I.p v) ≤ 2*N := by
  let C := A.filter (fun v => f v = i)
  change (∑ v ∈ C, I.p v) ≤ _
  by_cases h : C.Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image C b h
    obtain ⟨y,hy,hmax⟩ := exists_max_image C b h
    let last := s.toFinset.filter (fun v => b v = b y)
    have d₁ : Disjoint (beforeBlock A b x) C := by
      apply disjoint_left.mpr
      intro v hv hc
      exact not_lt.mpr (hmin v hc) (mem_filter.mp hv).2
    have d₂ : Disjoint (beforeBlock A b y) last := by
      apply disjoint_left.mpr
      intro v hv hlast
      exact ne_of_lt (mem_filter.mp hv).2 (mem_filter.mp hlast).2
    have hs : beforeBlock A b x ∪ C ⊆ beforeBlock A b y ∪ last := by
      intro v hv
      rcases mem_union.mp hv with hv | hv
      · obtain ⟨hv,hle⟩ := mem_filter.mp hv
        exact mem_union.mpr (.inl (mem_filter.mpr ⟨hv,lt_of_lt_of_le hle (hmin y hy)⟩))
      · have hv' := (mem_filter.mp hv).1
        rcases (hmax v hv).lt_or_eq with hlt | he
        · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hv',hlt⟩))
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨ha hv',he⟩))
    have hh := sum_le_sum_of_subset_of_nonneg (f := I.p) hs (fun v _ _ => I.pos v)
    rw [sum_union d₁, sum_union d₂] at hh
    have h₁ := hlo x
    have h₂ := hhi y
    rw [(mem_filter.mp hx).2] at h₁
    rw [(mem_filter.mp hy).2] at h₂
    have h₃ : (∑ v ∈ last, I.p v) < N := hl y (mem_filter.mp hy).1
    linarith only [h₁,h₂,h₃,hh]
  · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    positivity

private theorem count_bound (U : Finset ℕ) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ i ∈ U, (i:ℝ)*N ≤ M) : (U.card:ℝ)*N ≤ M + N := by
  by_cases hu : U.Nonempty
  · let m := U.max' hu
    have hs : U ⊆ range (m+1) := by
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (U.le_max' i hi))
    have hc := card_le_card hs
    rw [card_range] at hc
    have hc' : (U.card:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hc
    have hx := h m (U.max'_mem hu)
    linarith only [hx, mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α:=ℝ) N)]
  · rw [not_nonempty_iff_eq_empty.mp hu,card_empty,Nat.cast_zero,zero_mul]
    exact add_nonneg hm (Nat.cast_nonneg _)

/-- The cells are fixed from the block order and masses alone, so their
occupancies can be bounded simultaneously before selecting a sample. -/
theorem cells {o : ℕ} {T L k : ℝ} {g : ℕ}
    (h : Input I o s T L k g) (b : ℕ → ℕ)
    (ord : Partition.Ordered I.D.d (diameter L g) s.toFinset b)
    {N : ℕ} (hN : 4000 ≤ N) : Nonempty (Cells I s b N) := by
  have hn : 0 < N := by omega
  obtain ⟨H,hH,hh⟩ := heavy_set I s h.distinct b (fun v hv => (ord v hv).1) hn
  let A := s.toFinset.filter (fun v => b v ∉ H)
  have ha : A ⊆ s.toFinset := filter_subset _ _
  have hl : ∀ v ∈ A, blockMass I s b (b v) < N := by
    intro v hv
    exact lt_of_not_ge (fun h' => (mem_filter.mp hv).2 ((hh _).mpr h'))
  let z : ℕ → ℝ := fun x => ∑ v ∈ beforeBlock A b x, I.p v
  have mz (x : ℕ) : z x ≤ mass I.p s := by
    rw [← enum_mass I s h.distinct]
    exact sum_le_sum_of_subset_of_nonneg
      ((show beforeBlock A b x ⊆ A from filter_subset _ _).trans ha) (fun v _ _ => I.pos v)
  have ms : mass I.p s ≤ (s.length:ℝ) := by
    simpa using (mass_cap (p := I.p) (a := 1) (xs := s) (fun v _ => I.le v))
  have hx : ∀ x : ℕ, ∃ i : ℕ, (i:ℝ)*N ≤ z x ∧ z x < ((i:ℝ)+1)*N :=
    fun x => quantize (sum_nonneg (fun v _ => I.pos v)) ((mz x).trans ms) hn
  let f := fun x => (hx x).choose
  have hlo : ∀ x, (f x:ℝ)*N ≤ z x := fun x => (hx x).choose_spec.1
  have hhi : ∀ x, z x < ((f x:ℝ)+1)*N := fun x => (hx x).choose_spec.2
  have hm : ∀ x y, b x ≤ b y → f x ≤ f y := by
    intro x y hxy
    have wz : z x ≤ z y := before_mono I hxy
    have hb := lt_of_le_of_lt ((hlo x).trans wz) (hhi y)
    by_contra h'
    have hb' : (f y:ℝ)+1 ≤ (f x:ℝ) := by exact_mod_cast (show f y + 1 ≤ f x by omega)
    exact not_lt.mpr (mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg N)) hb
  let U := A.image f
  let cell := fun i => A.filter (fun v => f v = i)
  have bound : ∀ i ∈ U, (i:ℝ)*N ≤ mass I.p s := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact (hlo x).trans (mz x)
  have hlen := (h.distinct.subperm h.clients).length_le
  have hlen' : (s.length:ℝ) ≤ I.vertices.length := Nat.cast_le.mpr hlen
  have hsize : U.card ≤ I.vertices.length :=
    card_image_le.trans ((card_le_card ha).trans (s.toFinset_card_le.trans hlen))
  refine ⟨⟨H,f,U,cell,hH,price_cell I s b A ha hl f hlo hhi,?_,?_,hm,hsize,
    count_bound U (mass_nonneg I.pos s) bound,?_,bound,hh⟩⟩
  · intro i v
    simp [cell,A,and_assoc]
  · intro i
    constructor
    · intro hv
      obtain ⟨x,hx,hi⟩ := mem_image.mp hv
      exact ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩
    · rintro ⟨x,hx⟩
      exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have hv := h.clients (List.mem_toFinset.mp (ha hx))
    have hpos : 0 < (I.vertices.length:ℝ) :=
      Nat.cast_pos.mpr (List.length_pos_of_mem hv)
    have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    by_contra nh
    have he : (I.vertices.length:ℝ) ≤ (f x:ℝ) := Nat.cast_le.mpr (le_of_not_gt nh)
    have hi' := (hlo x).trans (((mz x).trans ms).trans hlen')
    linarith only [hi', mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) N),
      mul_lt_mul_of_pos_left hn' hpos]

end Gap.Target
end
