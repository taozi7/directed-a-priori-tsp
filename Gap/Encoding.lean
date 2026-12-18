import Gap.RankBins
import Gap.Product
import Gap.Parameters
import Mathlib.Data.Fintype.EquivFin

/-!
# Section 7.2 — uniformity over the actual descriptions

There can be arbitrarily many histories of track changes outside a fixed
cell. Only the local endpoints, the equivalence matrix, the selected class
representatives, and the identifier of the preassigned cell are encoded.
A collision preserves both the feasible sample event and the set of
customers whose hits are counted. We never compare optimal flows in
different dependent network types.

The probability bound takes the union over *all* admissible poor
descriptions, with any number of labels up to Q. In particular the
description may be chosen after observing the entire sample.
-/

noncomputable section
namespace Gap.Encoding
open Gap.Occupancy Gap.RankGeometry Gap.Tracks
open scoped Classical

variable {V Ω α : Type} {n Q m r : ℕ}

/-- The cell catalogue and customer numbering are fixed before sampling.
Numbers need be injective only within a cell. -/
structure Catalogue (V : Type) (n : ℕ) where
  members : Fin n → V → Prop
  number : V → Fin n
  inj : ∀ a x y, members a x → members a y → number x = number y → x = y

def catalogue [Fintype V] (members : Fin (Fintype.card V) → V → Prop) :
    Catalogue V (Fintype.card V) where
  members := members
  number := Fintype.equivFin V
  inj _ _ _ _ _ h := (Fintype.equivFin V).injective h

/-- Two consecutive blocks in an array. -/
def join (f : Fin m → α) (g : Fin n → α) : Fin (m + n) → α :=
  Fin.addCases (motive := fun _ => α) f g

theorem join_inj {f f' : Fin m → α} {g g' : Fin n → α}
    (e : join f g = join f' g') : f = f' ∧ g = g' := by
  constructor
  · funext i
    simpa only [join, Fin.addCases_left] using congrFun e (Fin.castAdd n i)
  · funext i
    simpa only [join, Fin.addCases_right] using congrFun e (Fin.natAdd m i)

/-- The first Q fields are entrances and the last Q exits. -/
def ends (f g : Fin Q → α) (i : Fin (2*Q)) := join f g (Fin.cast (two_mul Q) i)

theorem ends_inj {f f' g g' : Fin Q → α} (e : ends f g = ends f' g') :
    f = f' ∧ g = g' := by
  apply join_inj
  funext i
  exact congrFun e (Fin.cast (two_mul Q).symm i)

def pad (z : α) (f : Fin r → α) (i : Fin Q) : α :=
  if h : i.val < r then f ⟨i.val,h⟩ else z

theorem pad_inj (h : r ≤ Q) {f g : Fin r → α} {z : α}
    (e : (pad z f : Fin Q → α) = pad z g) : f = g := by
  funext i
  simpa [pad, i.isLt] using congrFun e (i.castLE h)

def bit (P : Prop) : Fin 2 := if P then 1 else 0

theorem bit_inj {P R : Prop} (h : bit P = bit R) : P ↔ R := by
  by_cases hp : P <;> by_cases hr : R <;> simp [bit, hp, hr] at h ⊢

/-- Matrix coordinates outside the actual r by r square are zero. -/
def matrix (h : r ≤ Q) (R : Fin r → Fin r → Prop) (k : Fin (Q*Q)) : Fin 2 :=
  bit (∃ i j, Coding.pair (i.castLE h) (j.castLE h) = k ∧ R i j)

theorem matrix_at (h : r ≤ Q) (R : Fin r → Fin r → Prop) (i j : Fin r) :
    matrix h R (Coding.pair (i.castLE h) (j.castLE h)) = bit (R i j) := by
  unfold matrix
  apply congrArg bit
  apply propext
  constructor
  · rintro ⟨x, y, e, hr⟩
    obtain ⟨h1, h2⟩ := Coding.pair_inj e
    rw [Fin.castLE_inj.mp h1, Fin.castLE_inj.mp h2] at hr
    exact hr
  · exact fun hr => ⟨i, j, rfl, hr⟩

def same (F : Family (Fin r) V) := Same (steps F.cells) F.m F.j

/-- The empty symbol is zero and each genuine endpoint uses its number
plus one. The skipped track's arbitrary formal endpoints are ignored. -/
def field (A : Catalogue V n) (F : Family (Fin r) V) (f : Fin r → V)
    (i : Fin r) : Fin (n+1) :=
  if F.c.visits i then (A.number (f i)).succ else 0

def mark (S : Finset (Fin r)) (i : Fin r) : Fin 2 := bit (i ∈ S)

structure Record (V : Type) (n Q : ℕ) where
  site : Fin n
  len : Fin (Q+1)
  F : Family (Fin len.val) V
  S : Finset (Fin len.val)

def encode (A : Catalogue V n) (D : Record V n Q) : Coding.Code n Q where
  cell := D.site
  len := D.len
  fields := ends (pad 0 (field A D.F D.F.c.first)) (pad 0 (field A D.F D.F.c.last))
  bits := join (matrix (Nat.le_of_lt_succ D.len.isLt) (same D.F)) (pad 0 (mark D.S))

structure Agrees (F G : Family (Fin r) V) (S T : Finset (Fin r)) : Prop where
  members : ∀ x, F.c.member x ↔ G.c.member x
  short : ∀ x y, F.c.short x y ↔ G.c.short x y
  visits : ∀ i, F.c.visits i ↔ G.c.visits i
  first : ∀ i, F.c.visits i → F.c.first i = G.c.first i
  last : ∀ i, F.c.visits i → F.c.last i = G.c.last i
  equivalent : ∀ i j, same F i j ↔ same G i j
  selected : ∀ i, i ∈ S ↔ i ∈ T

/-- Membership and the arc threshold are fixed by the catalogue and
the metric, independently of the track history. -/
def Matches (A : Catalogue V n) (d : V → V → ℝ) (τ : ℝ) (D : Record V n Q) : Prop :=
  (∀ v, D.F.c.member v ↔ A.members D.site v) ∧
  ∀ x y, D.F.c.short x y ↔ d x y ≤ τ

variable {A : Catalogue V n} {d : V → V → ℝ} {τ : ℝ}

theorem agrees {a : Fin n} {k : Fin (Q+1)} {F G : Family (Fin k.val) V}
    {S T : Finset (Fin k.val)}
    (hf : Matches A d τ (Record.mk a k F S)) (hg : Matches A d τ (Record.mk a k G T))
    (he : encode A (Record.mk a k F S) = encode A (Record.mk a k G T)) :
    Agrees F G S T := by
  have hk := Nat.le_of_lt_succ k.isLt
  obtain ⟨hf1,hf2⟩ := ends_inj (congrArg Coding.Code.fields he)
  have first : field A F F.c.first = field A G G.c.first := pad_inj hk hf1
  have last : field A F F.c.last = field A G G.c.last := pad_inj hk hf2
  obtain ⟨hm, hs⟩ := join_inj (congrArg Coding.Code.bits he)
  have marks : mark S = mark T := pad_inj hk hs
  have visits (i) : F.c.visits i ↔ G.c.visits i := by
    have h := congrFun first i
    by_cases h1 : F.c.visits i <;> by_cases h2 : G.c.visits i <;>
      simp [field, h1, h2, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)] at h ⊢
  refine ⟨fun x => (hf.1 x).trans (hg.1 x).symm,
    fun x y => (hf.2 x y).trans (hg.2 x y).symm, visits, ?_, ?_, ?_,
    fun i => bit_inj (congrFun marks i)⟩
  · intro i hi
    have hi' := (visits i).mp hi
    apply A.inj a _ _ ((hf.1 _).mp (F.c.endpoints i hi).1)
      ((hg.1 _).mp (G.c.endpoints i hi').1)
    apply Fin.succ_injective n
    simpa only [field, if_pos hi, if_pos hi'] using congrFun first i
  · intro i hi
    have hi' := (visits i).mp hi
    apply A.inj a _ _ ((hf.1 _).mp (F.c.endpoints i hi).2.1)
      ((hg.1 _).mp (G.c.endpoints i hi').2.1)
    apply Fin.succ_injective n
    simpa only [field, if_pos hi, if_pos hi'] using congrFun last i
  · intro i j
    apply bit_inj
    rw [← matrix_at hk (same F), ← matrix_at hk (same G)]
    exact congrFun hm _

variable {F G : Family (Fin r) V} {S T : Finset (Fin r)}

theorem Agrees.symm (h : Agrees F G S T) : Agrees G F T S where
  members x := (h.members x).symm
  short x y := (h.short x y).symm
  visits i := (h.visits i).symm
  first i hi := (h.first i ((h.visits i).mpr hi)).symm
  last i hi := (h.last i ((h.visits i).mpr hi)).symm
  equivalent i j := (h.equivalent i j).symm
  selected i := (h.selected i).symm

theorem Agrees.transfer (h : Agrees F G S T) {X : V → Prop}
    (hs : F.Sample d τ X) : G.Sample d τ X := by
  obtain ⟨w, hw, bound, cover⟩ := hs
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨hi, hm⟩ := hw i x hx
    exact ⟨(h.visits i).mp hi, (h.members x).mp hm⟩
  · intro i hi
    have hi' := (h.visits i).mpr hi
    rw [← h.first i hi', ← h.last i hi']
    exact bound i hi'
  · exact fun x hx => cover x ((h.members x).mpr hx)

theorem Agrees.candidate (h : Agrees F G S T) {i : Fin r} {x : V}
    (hx : F.c.candidate i x) : G.c.candidate i x := by
  obtain ⟨hi, hm, hs, ht⟩ := hx
  refine ⟨(h.visits i).mp hi, (h.members x).mp hm, ?_, ?_⟩
  · rw [← h.first i hi]
    exact (h.short _ _).mp hs
  · rw [← h.last i hi]
    exact (h.short _ _).mp ht

variable [Fintype V]

theorem Agrees.covered (h : Agrees F G S T) : F.covered S ⊆ G.covered T := by
  intro x hx
  obtain ⟨hu, i, hi, j, hj, hv⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hu, i, (h.selected _).mp hi, j,
    (h.equivalent i j).mp hj, h.candidate hv⟩

theorem collision {P D : Record V n Q}
    (hp : Matches A d τ P) (hd : Matches A d τ D)
    (he : Coding.pack (encode A P) = Coding.pack (encode A D)) :
    (∀ X, P.F.Sample d τ X ↔ D.F.Sample d τ X) ∧ P.F.covered P.S = D.F.covered D.S := by
  have he' := Coding.pack_inj he
  cases P with | mk a k F S =>
  cases D with | mk b l G T =>
  have e1 : a = b := congrArg Coding.Code.cell he'
  have e2 : k = l := congrArg Coding.Code.len he'
  subst b
  subst l
  have h := agrees hp hd he'
  exact ⟨fun _ => ⟨h.transfer, h.symm.transfer⟩,
    Finset.Subset.antisymm h.covered h.symm.covered⟩

variable [DecidableEq V]

/-- Geometrically admissible poor configurations. No visit sequence or
sample is used by this predicate. -/
structure Poor (M : Law V Ω) (u : Parameters) (A : Catalogue V n)
    (d : V → V → ℝ) (τ : ℝ) (D : Record V n Q) : Prop where
  matchesCell : Matches A d τ D
  small : D.F.Representatives D.S u.C
  atom : ∀ v ∈ D.F.covered D.S, 10000000 * u.g * M.p v ≤ 1
  budget : (∑ i ∈ D.S, (D.F.rebase i).value) < 10 * u.N * u.g

def Excess (M : Law V Ω) (u : Parameters) (d : V → V → ℝ) (τ : ℝ)
    (D : Record V n Q) (ω : Ω) : Prop :=
  D.F.Sample d τ (fun v => M.X v ω = true) ∧ u.N / 100 < M.hits (D.F.covered D.S) ω

/-- The whole event attached to a packed index, including all different
histories giving rise to the same index. -/
def Bucket (M : Law V Ω) (u : Parameters) (A : Catalogue V n) (d : V → V → ℝ)
    (τ : ℝ) (k : Fin (Coding.count n Q)) (ω : Ω) : Prop :=
  ∃ D : Record V n Q, Poor M u A d τ D ∧ Coding.pack (encode A D) = k ∧
    Excess M u d τ D ω

theorem bucket_bound (M : Law V Ω) (u : Parameters) (A : Catalogue V n)
    (md : Metric d) (τ : ℝ) (k : Fin (Coding.count n Q)) :
    M.P (Bucket M u A d τ k) ≤
      u.scale.ε + u.scale.ε + (1 - u.scale.δ) ^ u.scale.B := by
  by_cases h : ∃ D : Record V n Q, Poor M u A d τ D ∧ Coding.pack (encode A D) = k
  · obtain ⟨D, hd, hk⟩ := h
    have he : Bucket M u A d τ k = Excess M u d τ D := by
      funext ω
      apply propext
      constructor
      · rintro ⟨P, hp, hk', hs, hh⟩
        obtain ⟨hsame, hset⟩ := collision hp.matchesCell hd.matchesCell (hk'.trans hk.symm)
        rw [hset] at hh
        exact ⟨(hsame _).mp hs, hh⟩
      · exact fun hx => ⟨D, hd, hk, hx⟩
    rw [he]
    exact D.F.poor_cell M u md (fun x y => (hd.matchesCell.2 x y).mpr)
      hd.small hd.atom hd.budget
  · have he : Bucket M u A d τ k = fun _ => False := by
      funext ω
      apply propext
      exact ⟨fun ⟨D, hd, hk, _⟩ => h ⟨D, hd, hk⟩, False.elim⟩
    rw [he, M.impossible]
    exact add_nonneg (add_nonneg u.scale.ε_nonneg u.scale.ε_nonneg)
      (pow_nonneg (sub_nonneg.mpr u.scale.δ_le) _)

/-- No preselected map from codes to families is required. -/
def Bad (Q : ℕ) (M : Law V Ω) (u : Parameters) (A : Catalogue V n)
    (d : V → V → ℝ) (τ : ℝ) (ω : Ω) : Prop :=
  ∃ D : Record V n Q, Poor M u A d τ D ∧ Excess M u d τ D ω

theorem uniform (M : Law V Ω) (u : Parameters) (A : Catalogue V n)
    (md : Metric d) (τ : ℝ) (m : ℕ)
    (size : 2^m * Coding.count n Q * 3 ≤ 2^u.j) :
    2 ^ m * M.P (Bad Q M u A d τ) ≤ 1 := by
  let p := u.scale.ε + u.scale.ε + (1 - u.scale.δ) ^ u.scale.B
  have htail : (2:ℝ) ^ u.j * u.scale.ε ≤ 1 :=
    (mul_inv_cancel₀ (pow_pos (by norm_num : (0:ℝ) < 2) u.j).ne').le
  have hblock := Law.blocks u.scale u.b u.j
    (mul_inv_cancel₀ (show (u.b:ℝ) ≠ 0 by linarith [u.b_ge])).symm.le le_rfl
  have hrate : (2:ℝ) ^ u.j * p ≤ 3 := by
    unfold p
    linarith only [htail, hblock]
  have hu : M.P (Bad Q M u A d τ) ≤ (Coding.count n Q : ℝ) * p := by
    let all := (Finset.univ : Finset (Fin (Coding.count n Q)))
    have h := M.finite_union all (Bucket M u A d τ) p
      (fun k _ => bucket_bound M u A md τ k)
    rw [show all.card = Coding.count n Q from Finset.card_fin _] at h
    apply le_trans _ h
    apply M.mono
    rintro ω ⟨D, hp, hx⟩
    exact ⟨Coding.pack (encode A D), Finset.mem_univ _, D, hp, rfl, hx⟩
  have hpos : (0:ℝ) < 2^u.j := pow_pos (by norm_num) _
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ (2:ℝ)^u.j * (2^m * (Coding.count n Q * p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (pow_nonneg (by norm_num) _)) hpos.le
    _ = 2^m * Coding.count n Q * (2^u.j * p) := by ring
    _ ≤ 2^m * Coding.count n Q * 3 :=
      mul_le_mul_of_nonneg_left hrate (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
    _ ≤ 2^u.j * 1 := by rw [mul_one]; exact_mod_cast size

theorem dyadic (M : Law V Ω) (u : Dyadic) (A : Catalogue V u.n)
    (md : Metric d) (τ : ℝ) :
    2 ^ (2^(u.d-1)) * M.P (Bad u.Q M u.parameters A d τ) ≤ 1 :=
  uniform M u.parameters A md τ _ (Coding.size u.large u.upper u.labels)

/-! ## The actual Bernoulli experiment and the original visit counts -/

open Gap.Model

omit [Fintype V] [DecidableEq V] in
theorem model_metric (I : Instance V) : Metric I.D.d :=
  ⟨I.D.self, I.D.pos, I.D.tri⟩

omit [Fintype V] in
theorem model_hits (I : Instance V) (s : Finset V) (ω : List V) :
    (law I).hits s ω = (s.filter (fun v => v ∈ ω)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  unfold Law.hits
  apply Finset.sum_congr rfl
  intro v _
  simp [law, trial]

/-- Eligibility is independent of the sample, including the bound on
actual activation probabilities for points in this particular cell. -/
structure Eligible (I : Instance V) (u : Dyadic) (A : Catalogue V u.n) (τ : ℝ)
    (D : Record V u.n u.Q) : Prop where
  matchesCell : Matches A I.D.d τ D
  small : D.F.Representatives D.S u.C
  atom : ∀ v, D.F.c.member v → v ∈ I.vertices ∧ 10000000 * u.g * I.p v ≤ 1
  budget : (∑ i ∈ D.S, (D.F.rebase i).value) < 10 * u.N * u.g

theorem Eligible.poor {I : Instance V} {u : Dyadic} {A : Catalogue V u.n}
    {D : Record V u.n u.Q} (h : Eligible I u A τ D) :
    Poor (law I) u.parameters A I.D.d τ D := by
  refine ⟨h.matchesCell, h.small, ?_, h.budget⟩
  intro v hv
  obtain ⟨_, _, _, _, _, hx⟩ := Finset.mem_filter.mp hv
  obtain ⟨hs, hp⟩ := h.atom v hx.2.1
  rw [actual_p I hs]
  exact hp

def Many (I : Instance V) (u : Dyadic) (A : Catalogue V u.n) (τ : ℝ) (ω : List V) : Prop :=
  ∃ D : Record V u.n u.Q, Eligible I u A τ D ∧
    D.F.Sample I.D.d τ (fun v => v ∈ ω) ∧
    u.N / 100 < ((D.F.covered D.S).filter (fun v => v ∈ ω)).card

theorem product (I : Instance V) (u : Dyadic) (A : Catalogue V u.n) (τ : ℝ) :
    2 ^ (2^(u.d - 1)) * prob I.p I.vertices (Many I u A τ) ≤ 1 := by
  apply le_trans _ (dyadic (law I) u A (model_metric I) τ)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
  apply (law I).mono
  rintro ω ⟨D, hd, hs, hmany⟩
  refine ⟨D, hd.poor, ?_, ?_⟩
  · simpa only [law, trial, decide_eq_true_eq] using hs
  · rw [model_hits]
    exact hmany

/-! ## Explicit batch specialization -/

open Gap.Target Gap.Target.Input

variable {I : Instance ℕ} {o : ℕ} {s : List ℕ} {T L k : ℝ} {g : ℕ}

theorem batch (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (N : ℕ) (hs : I.vertices.length ≤ N^100)
    (A : Catalogue (Customer s) I.vertices.length) (t : ℝ) :
    prob I.p I.vertices (Bad (labels I) (onBatch I s)
      (h.occupancy hl N hs).parameters A (batchMetric I s) t) ≤ 1/16 := by
  let a := h.occupancy hl N hs
  have h4 : 4 ≤ 2^(a.d-1) :=
    le_trans (show 4 ≤ 2^2 by decide)
      (Nat.pow_le_pow_right (by decide) (by have := a.large; omega))
  have h16 : (16:ℝ) ≤ 2^(2^(a.d-1)) := by
    rw [show (16:ℝ) = 2^4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) h4
  have bound := dyadic (onBatch I s) a A (directed I s) t
  let E := Bad (labels I) (onBatch I s) a.parameters A (batchMetric I s) t
  have hu : 16 * prob I.p I.vertices E ≤ 1 :=
    (mul_le_mul_of_nonneg_right h16 (prob_nonneg I E)).trans bound
  change prob I.p I.vertices E ≤ _
  linarith only [hu]

/-- A configuration selected after observing the sample. Its only
numerical restrictions are exactly the class size and flow budget. -/
structure Actual (I : Instance ℕ) (s : List ℕ) (N : ℕ) (L : ℝ) (g : ℕ)
    (A : Catalogue (Customer s) I.vertices.length) (t : ℝ)
    (D : Record (Customer s) I.vertices.length (labels I)) : Prop where
  matchesCell : Matches A (batchMetric I s) t D
  distinct : ∀ i ∈ D.S, ∀ j ∈ D.S, i ≠ j → ¬same D.F i j
  small : ∀ i ∈ D.S, (Fintype.card {j // (D.F.rebase i).member j} : ℝ) ≤
    1 + 4 / diameter L g
  budget : (∑ i ∈ D.S, (D.F.rebase i).value) < 10 * N * (g : ℝ)

theorem Actual.poor (h : Input I o s T L k g) (hl : 819200 ≤ L)
    {N : ℕ} (hs : I.vertices.length ≤ N^100)
    {A : Catalogue (Customer s) I.vertices.length} {t : ℝ}
    {D : Record (Customer s) I.vertices.length (labels I)} (ha : Actual I s N L g A t D) :
    Poor (onBatch I s) (h.occupancy hl N hs).parameters A (batchMetric I s) t D :=
  ⟨ha.matchesCell, ⟨ha.distinct, fun i hi => (h.le_cap_iff _).mpr (ha.small i hi)⟩,
    fun v _ => h.atom hl (List.mem_toFinset.mp v.property), ha.budget⟩

theorem actual_batch (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (N : ℕ) (hs : I.vertices.length ≤ N^100)
    (A : Catalogue (Customer s) I.vertices.length) (t : ℝ) :
    prob I.p I.vertices (fun w =>
      ∃ D : Record (Customer s) I.vertices.length (labels I), Actual I s N L g A t D ∧
        D.F.Sample (batchMetric I s) t (fun v => v.val ∈ w) ∧
        N / 100 < ((D.F.covered D.S).filter (fun v => v.val ∈ w)).card) ≤ 1/16 := by
  refine le_trans ((law I).mono ?_) (batch h hl N hs A t)
  rintro w ⟨D, ha, hv, hh⟩
  refine ⟨D, ha.poor h hl hs, ?_, ?_⟩
  · change D.F.Sample (batchMetric I s) t (fun v => trial v.val w = true)
    simpa only [trial, decide_eq_true_eq] using hv
  · rw [onBatch_hits]
    exact hh

/-- The original vertex order numbers the batch customers. A catalogue
may have spare slots, to be filled with empty cells. -/
def batchCatalogue (I : Instance ℕ) (s : List ℕ) (sub : s ⊆ I.vertices)
    (members : Fin I.vertices.length → Customer s → Prop) :
    Catalogue (Customer s) I.vertices.length where
  members := members
  number v := ⟨I.vertices.idxOf v.val,
    List.idxOf_lt_length (sub (List.mem_toFinset.mp v.property))⟩
  inj _ x y _ _ he := Subtype.ext ((List.idxOf_inj
    (sub (List.mem_toFinset.mp x.property))
    (sub (List.mem_toFinset.mp y.property))).mp (congrArg Fin.val he))

/-- The list of occurrences on all tracks belonging to the selected
classes. The enumeration of labels is immaterial for its length. -/
def selected (D : Record V n Q) (w : Fin D.len.val → List V) : List V :=
  (Finset.univ.filter (fun i => ∃ j ∈ D.S, same D.F j i)).toList.flatMap w

/-- The instantiated visits in a cell. The distinctness condition follows
for disjoint portions of a tour that visits each sampled customer once. -/
structure Visits (I : Instance ℕ) (s : List ℕ) (t : ℝ)
    (D : Record (Customer s) I.vertices.length (labels I))
    (sample : List ℕ) (w : Fin D.len.val → List (Customer s)) : Prop where
  hit : ∀ i v, v ∈ w i → D.F.c.visits i ∧ D.F.c.member v ∧ v.val ∈ sample
  length : ∀ i, D.F.c.visits i →
    route (batchMetric I s) (D.F.c.first i) (w i) (D.F.c.last i) ≤ t
  cover : ∀ v, D.F.c.member v → v.val ∈ sample → ∃ i, v ∈ w i
  distinct : (selected D w).Nodup

theorem Visits.sample {t : ℝ} {D : Record (Customer s) I.vertices.length (labels I)}
    {sample : List ℕ} {w : Fin D.len.val → List (Customer s)}
    (h : Visits I s t D sample w) :
    D.F.Sample (batchMetric I s) t (fun v => v.val ∈ sample) :=
  ⟨w, fun i v hv => ⟨(h.hit i v hv).1, (h.hit i v hv).2.1⟩, h.length, h.cover⟩

theorem Visits.selected_le {t : ℝ}
    {D : Record (Customer s) I.vertices.length (labels I)}
    {sample : List ℕ} {w : Fin D.len.val → List (Customer s)}
    (h : Visits I s t D sample w)
    (short : ∀ x y, batchMetric I s x y ≤ t → D.F.c.short x y) :
    (selected D w).length ≤ ((D.F.covered D.S).filter (fun v => v.val ∈ sample)).card := by
  rw [← List.toFinset_card_of_nodup h.distinct]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
  obtain ⟨_, j, hj, hsame⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hi)
  obtain ⟨hi', hcell, hx⟩ := h.hit i v hm
  have chain : (D.F.c.first i :: (w i ++ [D.F.c.last i])).Pairwise D.F.c.short :=
    (ordered_short (directed I s) (h.length i hi')).imp (fun {x y} => short x y)
  obtain ⟨hfirst, hlast⟩ := List.pairwise_cons.mp chain
  have cand : D.F.c.candidate i v :=
    ⟨hi', hcell, hfirst _ (List.mem_append.mpr (.inl hm)),
      (List.pairwise_append.mp hlast).2.2 _ hm _ (by simp)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, j, hj, i, hsame, cand⟩, hx⟩

/-- Finite §7.2 for the real batch experiment. Once the cell catalogue and
threshold are fixed, the entire record and the visits are quantified inside
the event. Thus no conditioning on the reference tour or its endpoints is
needed. The premises on actual visits are exposed in `Visits`. -/
theorem visits_batch (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (N : ℕ) (hs : I.vertices.length ≤ N^100)
    (members : Fin I.vertices.length → Customer s → Prop) (t : ℝ) :
    prob I.p I.vertices (fun sample =>
      ∃ D : Record (Customer s) I.vertices.length (labels I),
        Actual I s N L g (batchCatalogue I s h.clients members) t D ∧
        ∃ w, Visits I s t D sample w ∧ N / 100 < (selected D w).length) ≤ 1/16 := by
  refine le_trans ((law I).mono ?_) (actual_batch h hl N hs (batchCatalogue I s h.clients members) t)
  rintro sample ⟨D, hd, w, hw, hmany⟩
  exact ⟨D, hd, hw.sample, hmany.trans_le (hw.selected_le
    (fun x y => (hd.matchesCell.2 x y).mpr))⟩

end Gap.Encoding
