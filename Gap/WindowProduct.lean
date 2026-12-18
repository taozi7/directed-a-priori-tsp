import Gap.Budget
import Gap.Windows
import Gap.Product

/-!
# Product-model interpretation of sampling and windows

Both the reference sample and the later service sample use the explicit
product recursion of `Gap.Model`. They are quantified separately: the batch
may depend on the reference sample and its cost averages over a fresh sample.
-/

noncomputable section
namespace Gap.Model
open Gap.Windows
variable {V J : Type} [DecidableEq V]

def windowMean (I : Instance V) : Expectation (List V) where
  E := mean I.p I.vertices
  const := mean_const I.p I.vertices
  add := mean_add I.p I.vertices
  scale := mean_scale I.p I.vertices
  mono := mean_mono I I.vertices

def sampled (w : List V) (v : V) : Bool := trial v w

theorem window_service (I : Instance V) :
    Service (windowMean I) sampled (law I).p where
  nonneg := (law I).p_nonneg
  single := by
    intro v
    change mean I.p I.vertices (fun w => bit sampled w v) =
      mean I.p I.vertices (event (fun w => trial v w = true))
    congr 1
    funext w
    by_cases hv : trial v w = true <;> simp [bit, sampled, event, hv]
  pair := by
    intro u v huv
    have hd : Disjoint ({u} : Finset V) {v} := by simpa using (Ne.symm huv)
    have h := (law I).indep hd ((law I).coord_uses u (fun b => b = true))
      ((law I).coord_uses v (fun b => b = true))
    refine Eq.trans ?_ h
    change mean I.p I.vertices (fun w => bit sampled w u * bit sampled w v) =
      mean I.p I.vertices (event (fun w => trial u w = true ∧ trial v w = true))
    congr 1
    funext w
    by_cases hu : trial u w = true <;> by_cases hv : trial v w = true <;>
      simp [bit, sampled, event, hu, hv]

theorem window_independence (I : Instance V) :
    Independent (windowMean I) sampled (law I).p where
  nonneg := (law I).p_nonneg
  separate := by
    intro v xs hv k
    have hd : Disjoint ({v} : Finset V) xs.toFinset := by simpa using hv
    have h : Occupancy.Uses (law I).X xs.toFinset (fun w => k ≤ hitsIn (sampled w) xs) := by
      intro w z he
      have he' : xs.filter (sampled w) = xs.filter (sampled z) :=
        List.filter_congr (fun u hu => he u (List.mem_toFinset.mpr hu))
      simp only [hitsIn]
      rw [he']
    exact (law I).indep hd ((law I).coord_uses v (fun b => b = true)) h

omit [DecidableEq V] in
private theorem mass_congr {p q : V → ℝ} (xs : List V) (h : ∀ v ∈ xs, p v = q v) :
    mass p xs = mass q xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [mass, mass, h v (by simp), ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
omit [DecidableEq V] in

private theorem simultaneous_congr {p q : V → ℝ} {free : List V} {X : V → Bool}
    {family : List J} {C : J → V → Bool} {s : ℝ}
    (hp : ∀ v ∈ free, p v = q v) (h : Simultaneous free C family p s X) :
    Simultaneous free C family q s X := by
  intro js hj hl hh
  rw [← mass_congr (p := p) (q := q) (unionOf free C js)
    (fun v hv => hp v (List.mem_filter.mp hv).1)]
  exact h js hj hl hh

/-- Simultaneous sampling bound on an arbitrary fixed customer set. -/
theorem product_simultaneous (I : Instance V) {free : List V}
    (hd : free.Nodup) (hf : free ⊆ I.vertices) (C : J → V → Bool) (family : List J)
    {s : ℝ} (hs : 0 ≤ s) (hsmall : 2 * (family.length * s^50) ≤ 1) :
    prob I.p I.vertices (fun w => ¬ Simultaneous free C family I.p s (sampled w)) ≤
      2 * (family.length * s^50) := by
  have h := simultaneous_independent (window_independence I) hd C family hs hsmall
  refine le_trans (prob_mono (windowMean I) ?_) h
  intro w hw he
  exact hw (simultaneous_congr (fun _ hv => actual_p I (hf hv)) he)

/-- Mask noncustomers so the cap on probabilities is required only in S. -/
def mask (S w : List V) (v : V) := if v ∈ S then sampled w v else false

def weights (I : Instance V) (S : List V) (v : V) := if v ∈ S then I.p v else 0

theorem restricted_service (I : Instance V) {S : List V} (hf : S ⊆ I.vertices) :
    Service (windowMean I) (mask S) (weights I S) where
  nonneg := by intro v; unfold weights; split <;> simp [I.pos]
  single := by
    intro v
    by_cases hv : v ∈ S
    · have h := (window_service I).single v
      rw [actual_p I (hf hv)] at h
      simpa only [bit, weights, mask, if_pos hv] using h
    · simp [bit, weights, mask, hv, (windowMean I).const]
  pair := by
    intro u v huv
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · have h := (window_service I).pair u v huv
        rw [actual_p I (hf hu), actual_p I (hf hv)] at h
        simpa only [bit, weights, mask, if_pos hu, if_pos hv] using h
      · simp [bit, weights, mask, hv, (windowMean I).const]
    · simp [bit, weights, mask, hu, (windowMean I).const]

omit [DecidableEq V] in
theorem path_walk (I : Instance V) (x y : V) (xs : List V) :
    path I.D.d x xs y = walk I.D x xs y := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih => rw [path, walk, ih]

theorem masked_cost (I : Instance V) (o : V) {xs S : List V} (h : xs ⊆ S) :
    (windowMean I).E (fun w => path I.D.d o (xs.filter (mask S w)) o) = depotCost I o xs := by
  unfold depotCost windowMean
  simp only
  congr 1
  funext w
  rw [path_walk]
  have he : xs.filter (mask S w) = onSample w xs := by
    apply List.filter_congr
    intro v hv
    simp [mask, h hv, sampled, trial]
  rw [he]

/-- The 98 internal customers are indexed by the endpoints of a chosen
window. Disjointness of the windows makes these labels unambiguous. -/
def points (inside : V × V → List V) (i : V × V) :=
  i.1 :: (inside i ++ [i.2])

def span (I : Instance V) (inside : V × V → List V) (i : V × V) :=
  walk I.D i.1 (inside i) i.2

/-- A selected subsequence of windows in a reference tour, after
shortcutting everything between windows. -/
structure Packed (I : Instance V) (o : V) (S w : List V)
    (wins : List (V × V)) (inside : V × V → List V) : Prop where
  distinct : (wins.flatMap (points inside)).Nodup
  selected : wins.flatMap (points inside) ⊆ S
  sampled : wins.flatMap (points inside) ⊆ w
  hundred : ∀ i ∈ wins, (points inside i).length = 100
  cost : walk I.D o (wins.flatMap (points inside)) o ≤ 4

omit [DecidableEq V] in
theorem pack_of_tour {I : Instance V} {o : V} {S w tour : List V}
    {wins : List (V × V)} {inside : V × V → List V}
    (hd : tour.Nodup) (hs : tour ⊆ S) (hw : tour ⊆ w)
    (hlen : ∀ i ∈ wins, (points inside i).length = 100)
    (hc : walk I.D o tour o ≤ 4)
    (sub : (wins.flatMap (points inside)).Sublist tour) :
    Packed I o S w wins inside :=
  ⟨hd.sublist sub, List.Subset.trans sub.subset hs, List.Subset.trans sub.subset hw, hlen,
    le_trans (Route.shortcut I.D sub o o) hc⟩

omit [DecidableEq V] in
private theorem walk_split (I : Instance V) (x y z : V) (xs ys : List V) :
    walk I.D x (xs ++ y :: ys) z = walk I.D x xs y + walk I.D y ys z := by
  induction xs generalizing x with
  | nil => rfl
  | cons u us ih => rw [List.cons_append, walk, walk, ih, add_assoc]

omit [DecidableEq V] in
theorem reference_walk (I : Instance V) (o z : V)
    (wins : List (V × V)) (inside : V × V → List V) :
    reference I.D.d Prod.fst Prod.snd (span I inside) o wins z =
      walk I.D o (wins.flatMap (points inside)) z := by
  induction wins generalizing o with
  | nil => rfl
  | cons i js ih =>
    rw [reference, List.flatMap_cons, ih]
    simp only [points, span, List.cons_append, List.append_assoc, List.singleton_append,
      walk, walk_split, add_assoc, List.nil_append]

omit [DecidableEq V] in
private theorem through (I : Instance V) {inside : V × V → List V} {i : V × V}
    {v : V} (hv : v ∈ points inside i) :
    I.D.d i.1 v + I.D.d v i.2 ≤ span I inside i := by
  simp [points] at hv
  rcases hv with rfl | h | rfl
  · rw [I.D.self, zero_add]
    exact Route.direct I.D _ _ _
  · exact Route.shortcut I.D (List.singleton_sublist.mpr h) _ _
  · rw [I.D.self, add_zero]
    exact Route.direct I.D _ _ _

omit [DecidableEq V] in
private theorem endpoints {I : Instance V} {o : V} {S w : List V}
    {wins : List (V × V)} {inside : V × V → List V}
    (h : Packed I o S w wins inside) {i : V × V} (hi : i ∈ wins) :
    i ∈ S ×ˢ S := by
  apply List.mem_product.mpr
  constructor <;> apply h.selected <;> apply List.mem_flatMap.mpr <;>
    exact ⟨i, hi, by simp [points]⟩

private theorem packed_expansion {I : Instance V} {o : V} {S w : List V}
    {wins : List (V × V)} {inside : V × V → List V} {s : ℝ}
    {C : (V × V) → V → Bool} {family : List (V × V)}
    (hd : S.Nodup) (hf : S ⊆ I.vertices) (h : Packed I o S w wins inside)
    (hs : Simultaneous S C family I.p s (sampled w)) (hw : wins ⊆ family)
    (hc : ∀ i ∈ wins, ∀ v ∈ points inside i, C i v) :
    Expands C (weights I S) s wins S := by
  have hm : ∀ v ∈ S, I.p v = weights I S v := fun v hv => by simp [weights, hv]
  refine expansion_of_sample hd (restricted_service I hf).nonneg
    (simultaneous_congr hm hs) hw (points inside) h.distinct h.hundred ?_
  intro i hi v hv
  have hm' : v ∈ wins.flatMap (points inside) := List.mem_flatMap.mpr ⟨i, hi, hv⟩
  exact ⟨h.selected hm', by simp [sampled, trial, h.sampled hm'], hc i hi v hv⟩

def easySet (I : Instance V) (t : ℝ) (i : V × V) (v : V) : Bool :=
  decide (I.D.d i.1 v ≤ t ∧ I.D.d v i.2 ≤ t)

/-- The deterministic implication on the single simultaneous event. -/
theorem easy_product (I : Instance V) {o : V} {S w : List V}
    {wins : List (V × V)} {inside : V × V → List V} {a D t : ℝ} {g : ℕ}
    (hd : S.Nodup) (hf : S ⊆ I.vertices)
    (ha : 0 < a) (hD : 0 ≤ D) (ht : 0 ≤ t) (hp : ∀ v ∈ S, I.p v ≤ a)
    (hs : Simultaneous S (easySet I t) (S ×ˢ S) I.p (g*a) (sampled w))
    (pack : Packed I o S w wins inside)
    (hshort : ∀ i ∈ wins, span I inside i ≤ t)
    (hback : ∀ i ∈ wins, I.D.d i.2 i.1 ≤ 2*D) :
    ∃ l : List V, l.Nodup ∧ l ⊆ S ∧ wins.length * g ≤ 2 * l.length ∧
      depotCost I o l ≤ 4 + wins.length * (2*t*(g*a) + (D+t)*(g*a)^2) := by
  have hc : ∀ i ∈ wins, ∀ v ∈ points inside i, easySet I t i v := by
    intro i hi v hv
    have hh := le_trans (through I hv) (hshort i hi)
    apply decide_eq_true
    constructor <;> linarith [I.D.pos i.1 v, I.D.pos v i.2]
  have he := packed_expansion hd hf pack hs (fun _ hi => endpoints pack hi) hc
  have hmass : ∀ v, weights I S v ≤ a := by
    intro v; unfold weights; split
    · exact hp v (by assumption)
    · exact ha.le
  have href := pack.cost
  rw [← reference_walk] at href
  obtain ⟨gs, hg, hn, hb⟩ := easy_windows
    (x := Prod.fst) (y := Prod.snd) (len := span I inside)
    ⟨I.D.pos, I.D.tri⟩ (restricted_service I hf) hd ha hD ht hmass he
    (fun _ _ => Route.direct I.D _ _ _) href hback (fun _ _ _ hv => of_decide_eq_true hv)
  rw [masked_cost I o hg.available] at hb
  exact ⟨_, hg.distinct, hg.available, hn, hb⟩

/-- Quantitative easy-window lemma. All choices of windows, including
choices depending on the sample, are covered by the same exceptional set. -/
theorem easy_uniform (I : Instance V) (o : V) {S : List V} {a D t : ℝ} {g : ℕ}
    (hd : S.Nodup) (hf : S ⊆ I.vertices)
    (ha : 0 < a) (hD : 0 ≤ D) (ht : 0 ≤ t) (hp : ∀ v ∈ S, I.p v ≤ a)
    (hsmall : 2 * ((S.length:ℝ)^2 * (g*a)^50) ≤ 1) :
    prob I.p I.vertices (fun w => ¬ ∀ wins inside, Packed I o S w wins inside →
      (∀ i ∈ wins, span I inside i ≤ t) → (∀ i ∈ wins, I.D.d i.2 i.1 ≤ 2*D) →
      ∃ l : List V, l.Nodup ∧ l ⊆ S ∧ wins.length * g ≤ 2 * l.length ∧
        depotCost I o l ≤ 4 + wins.length * (2*t*(g*a) + (D+t)*(g*a)^2)) ≤
      2 * ((S.length:ℝ)^2 * (g*a)^50) := by
  have h₂ := product_simultaneous I hd hf (easySet I t) (S ×ˢ S)
    (show 0 ≤ g*a by positivity) (by simpa [List.length_product, pow_two] using hsmall)
  rw [List.length_product, Nat.cast_mul, ← pow_two] at h₂
  refine le_trans (prob_mono (windowMean I) ?_) h₂
  intro w hw hs
  exact hw (fun _ _ pack short back => easy_product I hd hf ha hD ht hp hs pack short back)

/- Relabel the fixed family after sampling. Repetitions in the map cause
no difficulty because simultaneous sampling counts ordered choices. -/
omit [DecidableEq V] in
private theorem relabel {K : Type} {S : List V} {X : V → Bool} {p : V → ℝ} {s : ℝ}
    {C : J → V → Bool} {family : List J} {wins : List K}
    (h : Simultaneous S C family p s X) (f : K → J)
    (hf : ∀ i ∈ wins, f i ∈ family) :
    Simultaneous S (fun i => C (f i)) wins p s X := by
  intro js hj hpos hcount
  have hsub : js.map f ⊆ family := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    exact hf a (hj ha)
  have he : unionOf S C (js.map f) = unionOf S (fun i => C (f i)) js := by
    unfold unionOf
    apply List.filter_congr
    intro v _
    simp [List.any_map, Function.comp_def]
  have ht := h _ hsub
  rw [List.length_map, he] at ht
  exact ht hpos hcount

omit [DecidableEq V] in
private theorem attained {S : List V} (f : V → ℝ) (b : ℝ)
    (h : ∃ x ∈ S, f x ≤ b) :
    ∃ y ∈ S, f y ≤ b ∧ ∀ z ∈ S, f z ≤ b → f z ≤ f y := by
  induction S with
  | nil => simp at h
  | cons x xs ih =>
    by_cases ht : ∃ y ∈ xs, f y ≤ b
    · obtain ⟨y, hy, hyb, hmax⟩ := ih ht
      by_cases hx : f x ≤ b ∧ f y ≤ f x
      · refine ⟨x, by simp, hx.1, ?_⟩
        intro z hz hzb
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · exact le_trans (hmax z hz hzb) hx.2
      · refine ⟨y, List.mem_cons_of_mem _ hy, hyb, ?_⟩
        intro z hz hzb
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_of_not_ge (fun h' => hx ⟨hzb, h'⟩)
        · exact hmax z hz hzb
    · obtain ⟨v, hv, hvb⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv
      · refine ⟨v, by simp, hvb, ?_⟩
        intro z hz hzb
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · exact (ht ⟨z,hz,hzb⟩).elim
      · exact (ht ⟨v,hv,hvb⟩).elim

def via (I : Instance V) (i : V × V) (v : V) := I.D.d i.1 v + I.D.d v i.2

/-- One label per triple. The third coordinate gives the last admitted
distance threshold, so no extra label is needed for empty sets. -/
def lightSet (I : Instance V) (S : List V) (k : (V × V) × V) (v : V) : Bool :=
  decide (v ∈ S ∧ via I k.1 v ≤ via I k.1 k.2)

theorem light_product (I : Instance V) {o : V} {S w : List V}
    {wins : List (V × V)} {inside : V × V → List V} {s : ℝ}
    (hd : S.Nodup) (hf : S ⊆ I.vertices)
    (hs : 0 ≤ s) (hp : ∀ v ∈ S, I.p v ≤ s)
    (hdiam : ∀ v ∈ S, ∀ u ∈ S, I.D.d v u ≤ 8)
    (he : Simultaneous S (lightSet I S) ((S ×ˢ S) ×ˢ S) I.p s (sampled w))
    (pack : Packed I o S w wins inside) :
    ∃ l : List V, l.Nodup ∧ l ⊆ S ∧ wins.length * s ≤ 2 * mass I.p l ∧
      depotCost I o l ≤ 8 + wins.length * (16*s^2) := by
  have hall : ∀ i : V × V, ∃ v, i ∈ wins →
      v ∈ S ∧ via I i v ≤ span I inside i ∧
        ∀ u ∈ S, via I i u ≤ span I inside i → via I i u ≤ via I i v := by
    intro i
    by_cases hi : i ∈ wins
    · have hw : ∃ u ∈ S, via I i u ≤ span I inside i :=
        ⟨i.1, (List.mem_product.mp (endpoints pack hi)).1, through I (by simp [points])⟩
      obtain ⟨v,hv⟩ := attained _ _ hw
      exact ⟨v, fun _ => hv⟩
    · exact ⟨i.1, fun h => (hi h).elim⟩
  let z := fun i => (hall i).choose
  have hz := fun i (hi : i ∈ wins) => (hall i).choose_spec hi
  let label := fun i => (i,z i)
  let C := fun i => lightSet I S (label i)
  have hfam := relabel (wins := wins) he label (fun i hi =>
    List.mem_product.mpr ⟨endpoints pack hi, (hz i hi).1⟩)
  have hc : ∀ i ∈ wins, ∀ v ∈ points inside i, C i v := by
    intro i hi v hv
    have hv' := pack.selected (List.mem_flatMap.mpr ⟨i,hi,hv⟩)
    exact decide_eq_true ⟨hv', (hz i hi).2.2 v hv' (through I hv)⟩
  have hx := packed_expansion hd hf pack hfam (fun _ h => h) hc
  have hmass : ∀ v, weights I S v ≤ s := by
    intro v; unfold weights; split
    · exact hp v (by assumption)
    · exact hs
  have href := pack.cost
  rw [← reference_walk] at href
  have hc' : ∀ i v, C i v → v ∈ S ∧ via I i v ≤ via I i (z i) :=
    fun i v hv => of_decide_eq_true hv
  obtain ⟨gs, hg, hn, hb⟩ := light_windows
    (x := Prod.fst) (y := Prod.snd) (len := span I inside)
    ⟨I.D.pos, I.D.tri⟩ (restricted_service I hf) hd hs hmass hx
    (fun _ _ => Route.direct I.D _ _ _) href
    (fun i _ v hv u hu => hdiam v (hc' i v hv).1 u (hc' i u hu).1)
    (fun i hi v hv => le_trans (hc' i v hv).2 (hz i hi).2.1)
  rw [masked_cost I o hg.available] at hb
  have hm : mass (weights I S) (gs.flatMap Prod.snd) = mass I.p (gs.flatMap Prod.snd) :=
    mass_congr _ (fun v hv => by simp [weights, hg.available hv])
  rw [hm] at hn
  exact ⟨_, hg.distinct, hg.available, hn, hb⟩

/-- The entire light-window implication has the one exceptional set from
simultaneous sampling. It holds for all subsequent choices of packed windows. -/
theorem light_uniform (I : Instance V) (o : V) {S : List V} {s : ℝ}
    (hd : S.Nodup) (hf : S ⊆ I.vertices)
    (hs : 0 ≤ s) (hp : ∀ v ∈ S, I.p v ≤ s)
    (hdiam : ∀ v ∈ S, ∀ u ∈ S, I.D.d v u ≤ 8)
    (hsmall : 2 * ((S.length:ℝ)^3 * s^50) ≤ 1) :
    prob I.p I.vertices (fun w => ¬ ∀ wins inside, Packed I o S w wins inside →
      ∃ l : List V, l.Nodup ∧ l ⊆ S ∧ wins.length * s ≤ 2 * mass I.p l ∧
        depotCost I o l ≤ 8 + wins.length * (16*s^2)) ≤
      2 * ((S.length:ℝ)^3 * s^50) := by
  have hlen : (((S ×ˢ S) ×ˢ S).length:ℝ) = (S.length:ℝ)^3 := by
    rw [List.length_product, List.length_product, Nat.cast_mul, Nat.cast_mul]
    ring
  have h₂ := product_simultaneous I hd hf (lightSet I S) ((S ×ˢ S) ×ˢ S)
    hs (by rw [hlen]; exact hsmall)
  rw [hlen] at h₂
  refine le_trans (prob_mono (windowMean I) ?_) h₂
  intro w hw he
  exact hw (fun _ _ pack => light_product I hd hf hs hp hdiam he pack)

/-- Use exactly the least integer number of windows meeting the threshold. -/
private theorem trim_count {M : ℝ} {n : ℕ} (hm : 2 ≤ M) (hn : M ≤ 10000 * n) :
    ∃ m : ℕ, m ≤ n ∧ M ≤ 10000 * m ∧ (m:ℝ) ≤ M := by
  have he : ∃ j : ℕ, M ≤ 10000 * j := ⟨n, hn⟩
  refine ⟨Nat.find he, Nat.find_min' he hn, Nat.find_spec he, ?_⟩
  have hi := Nat.find_spec he
  have hp : 0 < Nat.find he := by
    by_contra h
    rw [show Nat.find he = 0 by omega, Nat.cast_zero] at hi
    linarith
  have hmin := Nat.find_min he (m := Nat.find he - 1) (by omega)
  rw [Nat.cast_sub hp, Nat.cast_one] at hmin
  linarith

/-- The batch bound in M, with constants. Substitute a=1/k and
D=10^8 log(2g)/L. The parameter smallness hypotheses are explicit. -/
theorem easy_batch (I : Instance V) (o : V) {S : List V} {M a D t : ℝ} {g : ℕ}
    (hd : S.Nodup) (hf : S ⊆ I.vertices) (hm : 2 ≤ M)
    (ha : 0 < a) (hD : 0 ≤ D) (ht : 0 ≤ t) (hp : ∀ v ∈ S, I.p v ≤ a)
    (hsmall : 2 * ((S.length:ℝ)^2 * (g*a)^50) ≤ 1)
    (hga : g*a ≤ 1) (herr : t*M*(g*a) ≤ 1) :
    prob I.p I.vertices (fun w => ¬ ∀ wins inside, Packed I o S w wins inside →
      M ≤ 10000 * wins.length → (∀ i ∈ wins, span I inside i ≤ t) →
      (∀ i ∈ wins, I.D.d i.2 i.1 ≤ 2*D) →
      ∃ l : List V, l.Nodup ∧ l ⊆ S ∧ M * g ≤ 20000 * l.length ∧
        depotCost I o l ≤ 7 + M*D*(g*a)^2) ≤ 2 * ((S.length:ℝ)^2 * (g*a)^50) := by
  refine le_trans (prob_mono (windowMean I) ?_) (easy_uniform I o hd hf ha hD ht hp hsmall)
  intro w hw hu
  apply hw
  intro wins inside pack hwin hshort hback
  obtain ⟨m, hle, hlo, hhi⟩ := trim_count hm hwin
  have sub := List.take_sublist m wins
  have packed := pack_of_tour pack.distinct pack.selected pack.sampled
    (fun i hi => pack.hundred i (sub.subset hi)) pack.cost (sub.flatMap (points inside))
  obtain ⟨l, hld, hls, hlen, hcost⟩ := hu _ _ packed
    (fun i hi => hshort i (sub.subset hi)) (fun i hi => hback i (sub.subset hi))
  rw [List.length_take, min_eq_left hle] at hlen hcost
  refine ⟨l, hld, hls, ?_, ?_⟩
  · have hn : (m:ℝ) * g ≤ 2 * l.length := by exact_mod_cast hlen
    linarith [mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg g)]
  · have h₁ := mul_le_mul_of_nonneg_right hhi
      (show 0 ≤ 2*t*(g*a) + (D+t)*(g*a)^2 by positivity)
    have hM : 0 ≤ M := by linarith
    have h₂ := mul_le_mul_of_nonneg_left hga (show 0 ≤ t*M*(g*a) by positivity)
    linarith

/-- Finite form of the progress and cost of one light-remainder iteration.
The selected windows are all complete windows cut from a sample of size N. -/
theorem light_iteration (I : Instance V) {o : V} {S w : List V}
    {wins : List (V × V)} {inside : V × V → List V} {s M : ℝ} {N : ℕ}
    (hd : S.Nodup) (hf : S ⊆ I.vertices)
    (hs : 0 ≤ s) (hp : ∀ v ∈ S, I.p v ≤ s)
    (hdiam : ∀ v ∈ S, ∀ u ∈ S, I.D.d v u ≤ 8)
    (he : Simultaneous S (lightSet I S) ((S ×ˢ S) ×ˢ S) I.p s (sampled w))
    (pack : Packed I o S w wins inside)
    (hm : 400 ≤ M) (hn : M ≤ 2 * N) (hn' : (N:ℝ) ≤ 2 * M) (hw : wins.length = N/100) :
    ∃ l : List V, l.Nodup ∧ l ⊆ S ∧ M * s ≤ 800 * mass I.p l ∧
      depotCost I o l ≤ 8 + 16*M*s^2 := by
  obtain ⟨l, hld, hls, hlen, hcost⟩ := light_product I hd hf hs hp hdiam he pack
  have h₁ : (N:ℝ) ≤ 100 * wins.length + 99 := by
    have : N ≤ 100 * wins.length + 99 := by omega
    exact_mod_cast this
  have h₂ : (100:ℝ) * wins.length ≤ N := by
    have : 100 * wins.length ≤ N := by omega
    exact_mod_cast this
  have hlo : M ≤ 400 * wins.length := by linarith
  have hhi : (wins.length:ℝ) ≤ M := by linarith
  exact ⟨l, hld, hls, by linarith [mul_le_mul_of_nonneg_right hlo hs],
    by linarith [mul_le_mul_of_nonneg_right hhi (sq_nonneg s)]⟩

omit [DecidableEq V] in
private theorem ends {xs : List V} (hs : xs.length = 100) :
    ∃ (i : V × V) (mid : List V), xs = i.1 :: (mid ++ [i.2]) := by
  cases xs with
  | nil => simp at hs
  | cons x xs =>
    have hn : xs ≠ [] := by intro he; simp [he] at hs
    exact ⟨(x, xs.getLast hn), xs.dropLast, by simp [List.dropLast_append_getLast hn]⟩

/-- Cut the tour in order and discard its incomplete final window. -/
theorem complete_windows (tour : List V) (hd : tour.Nodup) :
    ∃ wins : List (V × V), ∃ inside : V × V → List V,
      (wins.flatMap (points inside)).Sublist tour ∧
      (∀ i ∈ wins, (points inside i).length = 100) ∧ wins.length = tour.length / 100 := by
  by_cases h : 100 ≤ tour.length
  · have ht : (tour.take 100).length = 100 := by rw [List.length_take, min_eq_left h]
    obtain ⟨i, mid, he⟩ := ends ht
    have hs := hd
    rw [← List.take_append_drop 100 tour, List.nodup_append] at hs
    obtain ⟨wins, inside, hsub, hlen, hcnt⟩ := complete_windows (tour.drop 100) hs.2.1
    let f : V × V → List V := fun j => if j = i then mid else inside j
    have hne : ∀ j ∈ wins, j ≠ i := by
      intro j hj hji
      subst j
      have hv : i.1 ∈ tour.drop 100 :=
        hsub.subset (List.mem_flatMap.mpr ⟨i,hj,by simp [points]⟩)
      exact List.disjoint_left.mp hs.2.2 (by rw [he]; simp : i.1 ∈ tour.take 100) hv
    have hf : ∀ j ∈ wins, points f j = points inside j := by
      intro j hj; simp [points, f, hne j hj]
    have hi : points f i = tour.take 100 := by rw [he]; simp [points, f]
    refine ⟨i :: wins, f, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, hi, List.flatMap_congr hf]
      simpa using (List.Sublist.append (List.Sublist.refl (tour.take 100)) hsub)
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hi, ht]
      · rw [hf j hj, hlen j hj]
    · rw [List.length_drop] at hcnt
      rw [List.length_cons]
      omega
  · exact ⟨[], fun _ => [], by simp, by simp, by simp [Nat.div_eq_of_lt (lt_of_not_ge h)]⟩
termination_by tour.length
decreasing_by rw [List.length_drop]; omega

omit [DecidableEq V] in
private theorem count_square {Ω : Type} (A : Ω → V → Bool) (w : Ω) (xs : List V) :
    mass (bit A w) xs ^ 2 = mass (bit A w) xs + 2 * pairs (bit A w) xs := by
  induction xs with
  | nil => simp [mass, pairs]
  | cons v vs ih =>
    have hv : bit A w v ^ 2 = bit A w v := by unfold bit; split <;> simp
    rw [mass, pairs]
    linarith

omit [DecidableEq V] in
theorem count_variance {Ω : Type} {e : Expectation Ω} {A : Ω → V → Bool} {p : V → ℝ}
    (h : Service e A p) {xs : List V} (hd : xs.Nodup) {M : ℝ} (hm : mass p xs = M) :
    e.E (fun w => (mass (bit A w) xs - M)^2) ≤ M := by
  have hf : (fun w => (mass (bit A w) xs - M)^2) =
      (fun w => M^2 + (1-2*M) * mass (bit A w) xs + 2 * pairs (bit A w) xs) := by
    funext w; linarith [count_square A w xs]
  rw [hf, e.add, e.add, e.const, e.scale, e.scale, expected_count h, expected_pairs h xs hd]
  have hb := pairs_bound p xs
  rw [hm] at hb ⊢
  linarith

private theorem favorable {Ω : Type} (e : Expectation Ω) (bad : Ω → Prop)
    (price n : Ω → ℝ) {M : ℝ} (hm : 400 ≤ M)
    (hb : e.prob bad ≤ 1 / 4) (hc : e.E price ≤ 1) (hn : ∀ w, 0 ≤ price w)
    (hv : e.E (fun w => (n w - M)^2) ≤ M) :
    ∃ w, ¬bad w ∧ price w ≤ 4 ∧ M ≤ 2 * n w ∧ n w ≤ 2 * M := by
  by_contra h
  have hpoint : ∀ w, 4*M^2 ≤ M^2 * price w + 16*(n w - M)^2 +
      (4*M^2) * indicator bad w := by
    intro w
    have hn' := mul_nonneg (sq_nonneg M) (hn w)
    by_cases hw : bad w
    · simp only [indicator, if_pos hw]
      linarith [sq_nonneg (n w - M)]
    simp only [indicator, if_neg hw]
    by_cases hp : price w ≤ 4
    · by_cases hl : M ≤ 2 * n w
      · have hu : 2*M < n w := lt_of_not_ge (fun hu => h ⟨w,hw,hp,hl,hu⟩)
        have h₁ := mul_nonneg (show 0 ≤ n w - 2*M by linarith)
          (show 0 ≤ n w by linarith)
        linarith [sq_nonneg M]
      · have h₁ := mul_nonneg (show 0 ≤ M - 2*n w by linarith)
          (show 0 ≤ 3*M - 2*n w by linarith)
        linarith
    · linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hp) (sq_nonneg M), sq_nonneg (n w-M)]
  have h₁ := e.mono hpoint
  rw [e.const, e.add, e.add, e.scale, e.scale, e.scale] at h₁
  unfold Expectation.prob at hb
  have hm' := mul_le_mul_of_nonneg_right hm (show 0 ≤ M by linarith)
  linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg M),
    mul_le_mul_of_nonneg_left hc (sq_nonneg M)]

/-- One iteration from the manuscript's expected reference-tour inequality.
Exists a *fixed* list with the stated progress and expected cost. -/
theorem light_step (I : Instance V) (o : V) {S : List V} {s M : ℝ}
    (hd : S.Nodup) (hf : S ⊆ I.vertices)
    (hs : 0 ≤ s) (hp : ∀ v ∈ S, I.p v ≤ s)
    (hdiam : ∀ v ∈ S, ∀ u ∈ S, I.D.d v u ≤ 8)
    (hm : 400 ≤ M) (hM : mass I.p S = M)
    (hsmall : 2 * ((S.length:ℝ)^3 * s^50) ≤ 1 / 4)
    (tour : List V → List V) (ht : ∀ w, (tour w).Perm (onSample w S))
    (hc : mean I.p I.vertices (fun w => walk I.D o (tour w) o) ≤ 1) :
    ∃ l : List V, l.Nodup ∧ l ⊆ S ∧ M * s ≤ 800 * mass I.p l ∧
      depotCost I o l ≤ 8 + 16*M*s^2 := by
  have hlen : (((S ×ˢ S) ×ˢ S).length:ℝ) = (S.length:ℝ)^3 := by
    rw [List.length_product, List.length_product, Nat.cast_mul, Nat.cast_mul]
    ring
  have h₂ := product_simultaneous I hd hf (lightSet I S) ((S ×ˢ S) ×ˢ S)
    hs (by rw [hlen]; linarith)
  rw [hlen] at h₂
  have he : mass (law I).p S = M :=
    (mass_congr S (fun _ hv => actual_p I (hf hv))).trans hM
  let bad := fun w => ¬ Simultaneous S (lightSet I S) ((S ×ˢ S) ×ˢ S) I.p s (sampled w)
  obtain ⟨w,hgood,hcost,hw,hw'⟩ := favorable (windowMean I) bad
    (fun w => walk I.D o (tour w) o) (fun w => mass (bit sampled w) S) hm
    (le_trans h₂ hsmall) hc (fun _ => Route.nonneg _ _ _ _)
    (count_variance (window_service I) hd he)
  have heq : mass (bit sampled w) S = ((tour w).length:ℝ) := by
    rw [active_count, (ht w).length_eq]
    rfl
  rw [heq] at hw hw'
  have hnd : (tour w).Nodup := (ht w).nodup_iff.mpr (hd.sublist List.filter_sublist)
  obtain ⟨wins,inside,sub,h100,hlen'⟩ := complete_windows (tour w) hnd
  have hsub : tour w ⊆ S := List.Subset.trans (ht w).subset List.filter_sublist.subset
  have hsw : tour w ⊆ w := by
    intro v hv
    exact of_decide_eq_true (List.mem_filter.mp ((ht w).subset hv)).2
  have pack := pack_of_tour hnd hsub hsw h100 hcost sub
  exact light_iteration I hd hf hs hp hdiam (not_not.mp hgood) pack hm hw hw' hlen'

omit [DecidableEq V] in
private theorem cycle_at_depot (I : Instance V) (o : V) (l r : List V) :
    cycle I.D (l ++ o :: r) = walk I.D o (r ++ l) o := by
  cases l with
  | nil => simp [cycle]
  | cons x xs =>
    rw [List.cons_append, cycle, walk_split, walk_split, add_comm]

/-- Rotate a realized optimum to the depot and shortcut noncustomers. -/
theorem reference_pointwise (I : Instance V) (o : V) {S w : List V}
    (hd : S.Nodup) (hf : S ⊆ I.vertices) (ho : o ∈ I.vertices)
    (hne : o ∉ S) (hw : o ∈ w) :
    minCost (onSample w S) (fun l => walk I.D o l o) ≤ post I w := by
  let full := best (onSample w I.vertices) (cycle I.D)
  have hp : full.Perm (onSample w I.vertices) := best_perm _ _
  have hh : o ∈ full := hp.mem_iff.mpr (List.mem_filter.mpr ⟨ho, decide_eq_true hw⟩)
  obtain ⟨l,r,he⟩ := List.append_of_mem hh
  have hrot : (o :: (r ++ l)).Perm full := by rw [he]; exact List.perm_append_comm (l₁ := o :: r) (l₂ := l)
  have hsub := hrot.trans hp
  have hnd : (o :: (r ++ l)).Nodup := hsub.nodup_iff.mpr (I.nodup.sublist List.filter_sublist)
  have heq : (onSample S (r ++ l)).Perm (onSample w S) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_cons.mp hnd).2.sublist List.filter_sublist)
      (hd.sublist List.filter_sublist)).mpr
    intro v
    have hv : v ∈ o :: (r ++ l) ↔ v ∈ onSample w I.vertices := hsub.mem_iff
    simp only [onSample, List.mem_filter, decide_eq_true_eq, List.mem_cons] at hv ⊢
    constructor
    · exact fun h => ⟨h.2, (hv.mp (.inr h.1)).2⟩
    · intro h
      have hn : v ≠ o := fun he' => hne (he' ▸ h.1)
      exact ⟨(hv.mpr ⟨hf h.1,h.2⟩).resolve_left hn,h.1⟩
  change _ ≤ cycle I.D full
  rw [he, cycle_at_depot]
  exact (min_le _ _ _ heq).trans (Route.shortcut I.D List.filter_sublist o o)

/-- The reference-tour inequality (equation (sample)) in the product model. -/
theorem reference_mean (I : Instance V) (o : V) {S : List V}
    (hd : S.Nodup) (hf : S ⊆ I.vertices) (ho : o ∈ I.vertices)
    (hne : o ∉ S) (hp : I.p o = 1) :
    mean I.p I.vertices (fun w =>
      minCost (onSample w S) (fun l => walk I.D o l o)) ≤ B I := by
  let f := fun w => minCost (onSample w S) (fun l => walk I.D o l o)
  have he : mean I.p I.vertices f = mean I.p I.vertices
      (fun w => if o ∈ w then f w else post I w) :=
    Budget.depot_congr I I.vertices o hp ho (fun w hw => by simp [hw])
  refine le_trans he.le (mean_mono I I.vertices ?_)
  intro w
  by_cases hw : o ∈ w
  · rw [if_pos hw]
    exact reference_pointwise I o hd hf ho hne hw
  · rw [if_neg hw]

/-- Light mass progress from a normalized depot instance, with no
probabilistic assumptions beyond the defining Bernoulli product. -/
theorem normalized_light_step (I : Instance V) (o : V) {S : List V} {s M : ℝ}
    (hd : S.Nodup) (hf : S ⊆ I.vertices) (ho : o ∈ I.vertices)
    (hne : o ∉ S) (hpo : I.p o = 1) (hB : B I ≤ 1)
    (hs : 0 ≤ s) (hp : ∀ v ∈ S, I.p v ≤ s)
    (hdiam : ∀ v ∈ S, ∀ u ∈ S, I.D.d v u ≤ 8)
    (hm : 400 ≤ M) (hM : mass I.p S = M)
    (hsmall : 2 * ((S.length:ℝ)^3 * s^50) ≤ 1 / 4) :
    ∃ l : List V, l.Nodup ∧ l ⊆ S ∧ M * s ≤ 800 * mass I.p l ∧
      depotCost I o l ≤ 8 + 16*M*s^2 :=
  light_step I o hd hf hs hp hdiam hm hM hsmall
    (fun w => best (onSample w S) (fun l => walk I.D o l o))
    (fun _ => best_perm _ _) ((reference_mean I o hd hf ho hne hpo).trans hB)

theorem singleton_exact (I : Instance V) (o v : V) (hv : v ∈ I.vertices) :
    depotCost I o [v] = (I.D.d o v + I.D.d v o) * I.p v := by
  have he : (fun w => walk I.D o (onSample w [v]) o) =
      fun w => (I.D.d o v + I.D.d v o) * bit sampled w v := by
    funext w
    by_cases h : v ∈ w <;> simp [onSample, bit, trial, sampled, h, walk, I.D.self]
  have hp := (window_service I).single v
  rw [actual_p I hv] at hp
  unfold depotCost
  rw [he, mean_scale]
  exact congrArg (fun z => (I.D.d o v + I.D.d v o) * z) hp

/-- The singleton trips in the last stage, with intervening depots removed. -/
theorem singleton_bound (I : Instance V) (o : V) (l : List V) (sub : l ⊆ I.vertices)
    (rad : ∀ v ∈ l, I.D.d o v + I.D.d v o ≤ 4) :
    depotCost I o l ≤ 4 * Gap.Windows.mass I.p l := by
  induction l with
  | nil => simp [depotCost, onSample, walk, I.D.self, mean_const, mass]
  | cons v vs ih =>
    have h₁ := ih (List.cons_subset.mp sub).2 (fun u hu => rad u (List.mem_cons_of_mem _ hu))
    have h₂ := mul_le_mul_of_nonneg_right (rad v (by simp)) (I.pos v)
    have h₃ := batches I o [v] vs
    rw [singleton_exact I o v (List.cons_subset.mp sub).1] at h₃
    rw [mass, mul_add]
    exact le_trans h₃ (add_le_add h₂ h₁)

end Gap.Model
end
