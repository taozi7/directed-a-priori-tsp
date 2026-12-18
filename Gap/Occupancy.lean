import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional occupancy bounds for fixed descriptions (§7.2)

We work on a common outcome type Ω, with a Boolean sampling coordinate for
each customer. A probability law on all events is supplied via elementary
probability identities and independence on disjoint coordinate blocks. No
independence of the description selected by the tour is required.

The principal theorem `Law.dyadic` bounds the probability of any bad
event covered by the jointly constrained descriptions. `Dyadic.ofBounds`
supplies its numerical parameters from the cap formula and elementary
bounds on logarithms and ceilings. The proof takes as inputs the atom
bound, the pooled budget, disjoint bins, the cap bound and the pointwise
witness for each bad outcome. Constructing the witnesses from tours and
checking the elementary log and ceiling bounds for the paper's actual
functions remain outside this file.
-/
noncomputable section
namespace Gap.Occupancy

namespace Coding

/-- Two fields in a mixed-radix index. -/
def pair {m n : Nat} (x : Fin m) (y : Fin n) : Fin (m*n) :=
  ⟨x.val*n+y.val, by
    have h := Nat.mul_le_mul_right n x.isLt
    rw [Nat.succ_mul] at h
    have hy := y.isLt
    omega⟩

theorem pair_inj {m n : Nat} {x x' : Fin m} {y y' : Fin n}
    (h : pair x y = pair x' y') : x = x' ∧ y = y' := by
  have he : x.val*n+y.val = x'.val*n+y'.val := congrArg Fin.val h
  have hy := y.isLt
  have hy' := y'.isLt
  have hx : x.val = x'.val := by
    by_cases h₁ : x.val < x'.val
    · have hm := Nat.mul_le_mul_right n h₁
      rw [Nat.succ_mul] at hm
      omega
    by_cases h₂ : x'.val < x.val
    · have hm := Nat.mul_le_mul_right n h₂
      rw [Nat.succ_mul] at hm
      omega
    omega
  rw [hx] at he
  exact ⟨Fin.ext hx, Fin.ext (by omega)⟩

/-- Pack k digits in base b. -/
def word {b : Nat} : (k : Nat) → (Fin k → Fin b) → Fin (b^k)
  | 0, _ => ⟨0, by simp⟩
  | k+1, f => Fin.cast (Nat.pow_succ b k).symm (pair (word k (fun i => f i.succ)) (f 0))

theorem word_inj {b : Nat} (k : Nat) {f g : Fin k → Fin b}
    (h : word k f = word k g) : f = g := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    have he : pair (word k (fun i => f i.succ)) (f 0) =
        pair (word k (fun i => g i.succ)) (g 0) := Fin.ext (congrArg Fin.val h)
    obtain ⟨hrest, hfirst⟩ := pair_inj he
    funext i
    refine Fin.cases hfirst ?_ i
    intro j
    exact congrFun (ih hrest) j

/-- There are at most n cells. The length field distinguishes padding
from empty labels. The 2Q endpoint fields allow the blank symbol, and the
last Q²+Q bits record an equivalence matrix and small-class designations. -/
structure Code (n Q : Nat) where
  cell : Fin n
  len : Fin (Q+1)
  fields : Fin (2*Q) → Fin (n+1)
  bits : Fin (Q*Q+Q) → Fin 2

def count (n Q : Nat) : Nat := n * (Q+1) * (n+1)^(2*Q) * 2^(Q*Q+Q)

def pack {n Q : Nat} (x : Code n Q) : Fin (count n Q) :=
  pair (pair (pair x.cell x.len) (word _ x.fields)) (word _ x.bits)

theorem pack_inj {n Q : Nat} {x y : Code n Q} (h : pack x = pack y) : x = y := by
  obtain ⟨h1, hbits⟩ := pair_inj h
  obtain ⟨h2, hfields⟩ := pair_inj h1
  obtain ⟨hcell, hlen⟩ := pair_inj h2
  have he := word_inj _ hfields
  have hb := word_inj _ hbits
  cases x
  cases y
  simp only at hcell hlen he hb
  cases hcell
  cases hlen
  cases he
  cases hb
  rfl

end Coding

open Finset

variable {V I Ω : Type*}

/-- Dependence only on sampling coordinates in s. -/
def Uses (X : V → Ω → Bool) (s : Finset V) (E : Ω → Prop) : Prop :=
  ∀ ω ω', (∀ v ∈ s, X v ω = X v ω') → (E ω ↔ E ω')

/-- A probability law with independent sampling coordinates. The two-event
factorization applies to arbitrary events on disjoint coordinate blocks. -/
structure Law (V Ω : Type*) where
  X : V → Ω → Bool
  P : (Ω → Prop) → ℝ
  nonneg : ∀ E, 0 ≤ P E
  sure : P (fun _ => True) = 1
  mono : ∀ {E F}, (∀ ω, E ω → F ω) → P E ≤ P F
  union_le : ∀ E F, P (fun ω => E ω ∨ F ω) ≤ P E + P F
  compl : ∀ E, P (fun ω => ¬ E ω) = 1 - P E
  indep : ∀ {s t : Finset V} {E F}, Disjoint s t → Uses X s E → Uses X t F →
    P (fun ω => E ω ∧ F ω) = P E * P F

namespace Law

variable (L : Law V Ω)

def p (v : V) : ℝ := L.P (fun ω => L.X v ω = true)
def mass (s : Finset V) : ℝ := ∑ v ∈ s, L.p v
def hits (s : Finset V) (ω : Ω) : ℕ := ∑ v ∈ s, if L.X v ω then 1 else 0

theorem le_one (E : Ω → Prop) : L.P E ≤ 1 := by
  rw [← L.sure]
  exact L.mono (fun _ _ => trivial)

theorem impossible : L.P (fun _ => False) = 0 := by
  simpa [L.sure] using L.compl (fun _ => True)

private theorem sum_scale (s : Finset I) (r : ℝ) (f : I → ℝ) :
    r * (∑ i ∈ s, f i) = ∑ i ∈ s, r * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, mul_add, ih]

theorem p_nonneg (v : V) : 0 ≤ L.p v := L.nonneg _
theorem p_le_one (v : V) : L.p v ≤ 1 := L.le_one _
theorem mass_nonneg (s : Finset V) : 0 ≤ L.mass s :=
  sum_nonneg (fun v _ => L.p_nonneg v)

theorem hits_uses (s : Finset V) (f : ℕ → Prop) :
    Uses L.X s (fun ω => f (L.hits s ω)) := by
  intro ω ω' h
  have he : L.hits s ω = L.hits s ω' := by
    unfold hits
    apply sum_congr rfl
    intro i hi
    rw [h i hi]
  exact iff_of_eq (congrArg f he)

theorem coord_uses (v : V) (f : Bool → Prop) :
    Uses L.X {v} (fun ω => f (L.X v ω)) := by
  intro ω ω' h
  exact iff_of_eq (congrArg f (h v (mem_singleton_self _)))

/-- One-sided Chernoff inequality at log 2, with its exact product factor. -/
theorem upper_tail (s : Finset V) (k : ℕ) :
    2 ^ k * L.P (fun ω => k ≤ L.hits s ω) ≤ ∏ i ∈ s, (1 + L.p i) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [L.sure]
    | succ k => simp [hits, L.impossible]
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have hp := L.p_nonneg i
    have hp' := L.p_le_one i
    cases k with
    | zero =>
      have h := ih 0
      simp [L.sure] at h ⊢
      exact one_le_mul_of_one_le_of_one_le (by linarith) h
    | succ k =>
      have hdis : Disjoint ({i} : Finset V) s := by simpa using hi
      have ha := L.indep hdis (L.coord_uses i (fun b => b = true))
        (L.hits_uses s (fun n => k ≤ n))
      have hb := L.indep hdis (L.coord_uses i (fun b => ¬ b = true))
        (L.hits_uses s (fun n => k + 1 ≤ n))
      rw [L.compl] at hb
      have hj : L.P (fun ω => k + 1 ≤ L.hits (insert i s) ω) ≤
          L.p i * L.P (fun ω => k ≤ L.hits s ω) +
          (1 - L.p i) * L.P (fun ω => k + 1 ≤ L.hits s ω) := by
        unfold p
        rw [← ha, ← hb]
        refine le_trans (L.mono ?_) (L.union_le _ _)
        intro ω h
        simp only [hits, sum_insert hi] at h ⊢
        cases hx : L.X i ω <;> simp [hx] at h ⊢ <;> omega
      have h1 := mul_le_mul_of_nonneg_left (ih k) (show 0 ≤ 2 * L.p i by linarith)
      have h2 := mul_le_mul_of_nonneg_left (ih (k + 1)) (show 0 ≤ 1 - L.p i by linarith)
      refine le_trans (mul_le_mul_of_nonneg_left hj (pow_nonneg (by norm_num) _)) ?_
      rw [pow_succ] at h2 ⊢
      linarith only [h1, h2]

/-- An elementary lower bound for receiving a hit. -/
theorem one_hit (s : Finset V) :
    L.mass s ≤ (1 + L.mass s) * L.P (fun ω => 1 ≤ L.hits s ω) := by
  classical
  have hmiss : (1 + L.mass s) * L.P (fun ω => ¬ 1 ≤ L.hits s ω) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp [mass, hits, L.sure]
    | @insert i s hi ih =>
      have e : (fun ω => ¬ 1 ≤ L.hits (insert i s) ω) =
          (fun ω => (¬ L.X i ω = true) ∧ ¬ 1 ≤ L.hits s ω) := by
        funext ω
        apply propext
        cases hx : L.X i ω <;> simp [hits, sum_insert hi, hx]
      have hdis : Disjoint ({i} : Finset V) s := by simpa using hi
      have hdep := L.indep hdis (L.coord_uses i (fun b => ¬ b = true))
        (L.hits_uses s (fun n => ¬ 1 ≤ n))
      rw [e, hdep, L.compl, ← mul_assoc]
      have ha : L.mass (insert i s) = L.p i + L.mass s := sum_insert hi
      rw [ha]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (L.nonneg _)) ih
      change (1 + (L.p i + L.mass s)) * (1 - L.p i) ≤ 1 + L.mass s
      linarith only [mul_nonneg (L.p_nonneg i) (add_nonneg (L.p_nonneg i) (L.mass_nonneg s))]
  rw [L.compl] at hmiss
  linarith

/-- Greedy extraction of a chunk with mass in [t,2t]. -/
theorem chunk {t : ℝ} (ht : 0 < t) (s : Finset V)
    (atom : ∀ v ∈ s, L.p v ≤ t) (hs : t ≤ L.mass s) :
    ∃ a ⊆ s, t ≤ L.mass a ∧ L.mass a ≤ 2*t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass] at hs; exact (not_le.mpr ht hs).elim
  | @insert i s hi ih =>
    by_cases h : t ≤ L.mass s
    · obtain ⟨a, ha, hl, hu⟩ := ih (fun v hv => atom v (mem_insert_of_mem hv)) h
      exact ⟨a, ha.trans (subset_insert _ _), hl, hu⟩
    · refine ⟨insert i s, Subset.rfl, hs, ?_⟩
      have e : L.mass (insert i s) = L.p i + L.mass s := sum_insert hi
      linarith [atom i (mem_insert_self _ _)]

/-- Repeated chunk extraction and independence. At r = c+1 the event is
precisely overflow. Choosing q = t/10 suffices whenever 0 < t ≤ 1. -/
theorem many_hits {t q : ℝ} (ht : 0 < t) (hq : 0 ≤ q)
    (hq' : q * (1+t) ≤ t) (s : Finset V) (r : ℕ)
    (atom : ∀ v ∈ s, L.p v ≤ t) (hs : 2 * r * t ≤ L.mass s) :
    q ^ r ≤ L.P (fun ω => r ≤ L.hits s ω) := by
  classical
  induction r generalizing s with
  | zero => simp [L.sure]
  | succ r ih =>
    rw [Nat.cast_succ] at hs
    have ht' : t ≤ L.mass s := by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) ht.le]
    obtain ⟨a, ha, hla, hua⟩ := L.chunk ht s atom ht'
    have hma : L.mass (s \ a) + L.mass a = L.mass s := sum_sdiff ha
    have hrec := ih (s \ a) (fun v hv => atom _ (mem_sdiff.mp hv).1) (by linarith)
    have hfirst : q ≤ L.P (fun ω => 1 ≤ L.hits a ω) := by
      have hprob := L.le_one (fun ω => 1 ≤ L.hits a ω)
      have hmul := mul_le_mul_of_nonneg_right hla (sub_nonneg.mpr hprob)
      apply le_of_mul_le_mul_right _ (show 0 < 1+t by linarith)
      linarith only [hmul, L.one_hit a, hq']
    rw [pow_succ]
    refine le_trans (mul_le_mul hrec hfirst hq (L.nonneg _)) ?_
    have hd : Disjoint (s \ a) a := sdiff_disjoint
    rw [← L.indep hd (L.hits_uses (s \ a) (fun n => r ≤ n)) (L.hits_uses a (fun n => 1 ≤ n))]
    apply L.mono
    intro ω h
    have he : L.hits (s \ a) ω + L.hits a ω = L.hits s ω := sum_sdiff ha
    exact he ▸ Nat.add_le_add h.1 h.2

theorem moment_nonneg (s : Finset V) : 0 ≤ ∏ v ∈ s, (1 + L.p v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j u hj hu =>
    rw [prod_insert hj]
    exact mul_nonneg (add_nonneg zero_le_one (L.p_nonneg j)) hu

/-- For a chunk of mass at most 1/2 the moment factor is at most two. -/
theorem moment_chunk (s : Finset V) (hs : 2 * L.mass s ≤ 1) :
    (∏ v ∈ s, (1 + L.p v)) ≤ 2 := by
  classical
  have h : (1 - L.mass s) * (∏ v ∈ s, (1 + L.p v)) ≤ 1 := by
    clear hs
    induction s using Finset.induction_on with
    | empty => simp [mass]
    | @insert i s hi ih =>
      have he : L.mass (insert i s) = L.p i + L.mass s := sum_insert hi
      rw [he, prod_insert hi, ← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (L.moment_nonneg s)) ih
      linarith only [mul_nonneg (L.p_nonneg i) (add_nonneg (L.p_nonneg i) (L.mass_nonneg s))]
  apply le_of_mul_le_mul_left _ (show 0 < 1 - L.mass s by linarith)
  linarith

/-- A dyadic version of the exponential estimate for the moment product.
At most r chunks of mass between 1/4 and 1/2 and one smaller chunk suffice. -/
theorem moment_bound (s : Finset V) (r : ℕ) (atom : ∀ v ∈ s, 4 * L.p v ≤ 1)
    (hs : 4 * L.mass s ≤ r) : (∏ v ∈ s, (1 + L.p v)) ≤ 2 ^ (r + 1) := by
  classical
  induction r generalizing s with
  | zero =>
    rw [Nat.cast_zero] at hs
    simpa using L.moment_chunk s (by linarith)
  | succ r ih =>
    by_cases h : 1/4 ≤ L.mass s
    · obtain ⟨a, ha, hla, hua⟩ := L.chunk (show (0:ℝ) < 1/4 by norm_num) s
        (fun v hv => by linarith [atom v hv]) h
      have hsum : L.mass (s \ a) + L.mass a = L.mass s := sum_sdiff ha
      rw [Nat.cast_succ] at hs
      have htail := ih (s \ a) (fun v hv => atom v (mem_sdiff.mp hv).1) (by linarith)
      have hsmall := L.moment_chunk a (by linarith)
      rw [← prod_sdiff ha, pow_succ _ (r + 1)]
      exact mul_le_mul htail hsmall (L.moment_nonneg a) (pow_nonneg (by norm_num) _)
    · refine le_trans (L.moment_chunk s (by linarith)) ?_
      rw [pow_succ]
      have h1 : (1:ℝ) ≤ 2 ^ (r+1) := one_le_pow₀ (by norm_num)
      linarith

/-- A common upper tail bound for the light and exceptional groups. -/
theorem light_tail (s : Finset V) (k r : ℕ) (ε : ℝ)
    (atom : ∀ v ∈ s, 4 * L.p v ≤ 1) (hs : 4 * L.mass s ≤ r)
    (hε : (2:ℝ) ^ (r+1) ≤ 2 ^ k * ε) :
    L.P (fun ω => k ≤ L.hits s ω) ≤ ε := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 ^ k from pow_pos (by norm_num) _)
  exact (L.upper_tail s k).trans ((L.moment_bound s r atom hs).trans hε)

def fit (U : I → Finset V) (c : I → ℕ) (s : Finset I) (ω : Ω) : Prop :=
  ∀ i ∈ s, L.hits (U i) ω ≤ c i

theorem fit_uses [DecidableEq V] (U : I → Finset V) (c : I → ℕ) (s : Finset I) :
    Uses L.X (s.biUnion U) (L.fit U c s) := by
  intro ω ω' h
  have aux (i : I) (hi : i ∈ s) : L.hits (U i) ω ≤ c i ↔ L.hits (U i) ω' ≤ c i :=
    L.hits_uses (U i) (fun n => n ≤ c i) ω ω'
      (fun v hv => h v (mem_biUnion.mpr ⟨i, hi, hv⟩))
  exact ⟨fun g i hi => (aux i hi).mp (g i hi), fun g i hi => (aux i hi).mpr (g i hi)⟩

/-- Independence of all overflow tests follows from disjointness of bins. -/
theorem fit_bound (U : I → Finset V) (c : I → ℕ) (s : Finset I)
    (hd : Set.PairwiseDisjoint (↑s) U) {δ : ℝ} (hδ : δ ≤ 1)
    (overflow : ∀ i ∈ s, δ ≤ L.P (fun ω => c i + 1 ≤ L.hits (U i) ω)) :
    L.P (L.fit U c s) ≤ (1 - δ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.le_one (L.fit U c ∅)
  | @insert i s hi ih =>
    have dis : Disjoint (U i) (s.biUnion U) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact hd (mem_insert_self _ _) (mem_insert_of_mem hj) (fun h => hi (h.symm ▸ hj))
    have e : L.fit U c (insert i s) =
        (fun ω => L.hits (U i) ω ≤ c i ∧ L.fit U c s ω) := by
      funext ω
      simp [fit]
    have h1 : L.P (fun ω => L.hits (U i) ω ≤ c i) ≤ 1 - δ := by
      have e1 : (fun ω => L.hits (U i) ω ≤ c i) =
          (fun ω => ¬ c i + 1 ≤ L.hits (U i) ω) := by
        funext ω
        apply propext
        omega
      rw [e1, L.compl]
      linarith [overflow i (mem_insert_self _ _)]
    have ht := ih (fun _ h _ h' => hd (mem_insert_of_mem h) (mem_insert_of_mem h'))
      (fun j hj => overflow _ (mem_insert_of_mem hj))
    rw [e, L.indep dis (L.hits_uses (U i) (fun n => n ≤ c i)) (L.fit_uses U c s),
      card_insert_of_not_mem hi, pow_succ, mul_comm]
    exact mul_le_mul ht h1 (L.nonneg _) (pow_nonneg (sub_nonneg.mpr hδ) _)

end Law

/-- All bins from all small classes in one fixed description. The exceptional
set may overlap the bins here, since the theorem counts its hits separately. -/
structure Description (I V : Type*) where
  Z : Finset V
  bins : Finset I
  U : I → Finset V
  c : I → ℕ
  disjoint : Set.PairwiseDisjoint (↑bins) U

/-- Finite numerical conditions. In the manuscript t = 1/(10^7 g),
q = t/10, δ = n^(-1/400), k is a tail threshold near N/1000, B near √N,
C an upper bound on the capacities, and nHits near N/100. The dyadic
estimate uses r slightly larger than four times the group masses. -/
structure Scale where
  t : ℝ
  q : ℝ
  δ : ℝ
  ε : ℝ
  nHits : ℕ
  k : ℕ
  B : ℕ
  C : ℕ
  r : ℕ
  t_pos : 0 < t
  t_small : 4 * t ≤ 1
  q_nonneg : 0 ≤ q
  chunk_prob : q * (1+t) ≤ t
  δ_nonneg : 0 ≤ δ
  δ_le : δ ≤ 1
  ε_nonneg : 0 ≤ ε
  tail : (2:ℝ) ^ (r+1) ≤ 2 ^ k * ε
  few : k + k + B * C ≤ nHits

namespace Law
variable (L : Law V Ω) (a : Scale) (d : Description I V)

/-- Conditions on a fixed poor description. The single budget bounds the
exceptional mass as well as the total mass of the light bins. -/
structure Poor : Prop where
  atom : ∀ v, v ∈ d.Z ∨ (∃ i ∈ d.bins, v ∈ d.U i) → L.p v ≤ a.t
  budget : 4 * (10*a.t) * ((d.Z.card:ℝ) + ∑ i ∈ d.bins, (d.c i:ℝ)) ≤ a.r
  capacity : ∀ i ∈ d.bins, d.c i ≤ a.C
  exponent : ∀ i ∈ d.bins, 0 < d.c i → a.δ ≤ a.q ^ (d.c i + 1)

def joint (ω : Ω) : Prop :=
  L.fit d.U d.c d.bins ω ∧
    a.nHits < L.hits d.Z ω + ∑ i ∈ d.bins, L.hits (d.U i) ω

/-- The joint event estimate for one fixed description. -/
theorem joint_bound (h : L.Poor a d) :
    L.P (L.joint a d) ≤ a.ε + a.ε + (1 - a.δ) ^ a.B := by
  classical
  let s := d.bins.filter (fun i => 0 < d.c i)
  let light := fun i => L.mass (d.U i) < 10*a.t * d.c i
  let l := s.filter light
  let H := s.filter (fun i => ¬ light i)
  have hs : s ⊆ d.bins := filter_subset _ _
  have hl : l ⊆ d.bins := (filter_subset _ _).trans hs
  have hH : H ⊆ d.bins := (filter_subset _ _).trans hs
  have disl : Set.PairwiseDisjoint (↑l) d.U :=
    fun _ hi _ hj => d.disjoint (hl hi) (hl hj)
  have disH : Set.PairwiseDisjoint (↑H) d.U :=
    fun _ hi _ hj => d.disjoint (hH hi) (hH hj)
  have hlow : 0 ≤ (1 - a.δ) ^ a.B := pow_nonneg (sub_nonneg.mpr a.δ_le) _
  by_cases many : a.B ≤ H.card
  · have overflow : ∀ i ∈ H, a.δ ≤ L.P (fun ω => d.c i + 1 ≤ L.hits (d.U i) ω) := by
      intro i hi
      have hh : 0 < d.c i := (mem_filter.mp (mem_filter.mp hi).1).2
      apply le_trans (h.exponent i (hH hi) hh)
      apply L.many_hits a.t_pos a.q_nonneg a.chunk_prob _ _
        (fun v hv => h.atom v (Or.inr ⟨i, hH hi, hv⟩))
      have hm : 10*a.t * d.c i ≤ L.mass (d.U i) := le_of_not_gt (mem_filter.mp hi).2
      have hc : (1:ℝ) ≤ d.c i := by exact_mod_cast (show 1 ≤ d.c i from hh)
      rw [Nat.cast_succ]
      linarith only [hm, a.t_pos, mul_le_mul_of_nonneg_left hc a.t_pos.le]
    have hp : L.P (L.joint a d) ≤ L.P (L.fit d.U d.c H) :=
      L.mono (fun _ g i hi => g.1 i (hH hi))
    have hm : (1-a.δ) ^ H.card ≤ (1-a.δ) ^ a.B :=
      pow_le_pow_of_le_one (sub_nonneg.mpr a.δ_le) (by linarith [a.δ_nonneg]) many
    exact (hp.trans (L.fit_bound d.U d.c H disH a.δ_le overflow)).trans
      (hm.trans (by linarith [a.ε_nonneg]))
  · have hsum : 0 ≤ ∑ i ∈ d.bins, (d.c i:ℝ) :=
      sum_nonneg (fun i _ => Nat.cast_nonneg _)
    have hZ : 4 * L.mass d.Z ≤ a.r := by
      have hz : L.mass d.Z ≤ (d.Z.card:ℝ) * a.t := by
        simpa using (sum_le_sum (s := d.Z) (fun i hi => h.atom i (Or.inl hi)))
      linarith only [hz, h.budget, mul_nonneg a.t_pos.le hsum,
        mul_nonneg a.t_pos.le (Nat.cast_nonneg (α := ℝ) d.Z.card)]
    have hL : 4 * L.mass (l.biUnion d.U) ≤ a.r := by
      have hl' : L.mass (l.biUnion d.U) ≤ 10*a.t * ∑ i ∈ d.bins, (d.c i:ℝ) := by
        unfold mass
        rw [sum_biUnion disl, sum_scale]
        apply le_trans (sum_le_sum (s := l) (g := fun i => 10*a.t * d.c i)
          (fun i hi => le_of_lt (show light i from (mem_filter.mp hi).2)))
        exact sum_le_sum_of_subset_of_nonneg hl
          (fun i _ _ => mul_nonneg (by linarith [a.t_pos]) (Nat.cast_nonneg _))
      linarith only [hl', h.budget, mul_nonneg a.t_pos.le (Nat.cast_nonneg (α := ℝ) d.Z.card)]
    have hzatom : ∀ v ∈ d.Z, 4 * L.p v ≤ 1 := fun v hv => by
      linarith [h.atom v (Or.inl hv), a.t_small]
    have hlatom : ∀ v ∈ l.biUnion d.U, 4 * L.p v ≤ 1 := by
      intro v hv
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
      linarith [h.atom v (Or.inr ⟨i, hl hi, hvi⟩), a.t_small]
    have htZ := L.light_tail d.Z a.k a.r a.ε hzatom hZ a.tail
    have htL := L.light_tail (l.biUnion d.U) a.k a.r a.ε hlatom hL a.tail
    have incl : ∀ ω, L.joint a d ω →
        a.k ≤ L.hits d.Z ω ∨ a.k ≤ L.hits (l.biUnion d.U) ω := by
      rintro ω ⟨hf, he⟩
      have hz : (∑ i ∈ s, L.hits (d.U i) ω) = ∑ i ∈ d.bins, L.hits (d.U i) ω := by
        apply sum_subset hs
        intro i hi hn
        have h0 : ¬ 0 < d.c i := fun hp => hn (mem_filter.mpr ⟨hi, hp⟩)
        have hi' := hf i hi
        omega
      have hp : (∑ i ∈ l, L.hits (d.U i) ω) + (∑ i ∈ H, L.hits (d.U i) ω) =
          ∑ i ∈ s, L.hits (d.U i) ω := sum_filter_add_sum_filter_not s light _
      have hl' : L.hits (l.biUnion d.U) ω = ∑ i ∈ l, L.hits (d.U i) ω := sum_biUnion disl
      have hh' : (∑ i ∈ H, L.hits (d.U i) ω) ≤ a.B * a.C := by
        have he' : (∑ i ∈ H, L.hits (d.U i) ω) ≤ ∑ _ ∈ H, a.C :=
          sum_le_sum (fun i hi => (hf i (hH hi)).trans (h.capacity i (hH hi)))
        apply he'.trans
        simpa using Nat.mul_le_mul_right a.C (le_of_not_ge many)
      have := a.few
      omega
    have hu := (L.mono incl).trans (L.union_le _ _)
    linarith

/-- No independence is needed between different descriptions or cells. -/
theorem finite_union {D : Type*} (S : Finset D) (E : D → Ω → Prop)
    (b : ℝ) (h : ∀ i ∈ S, L.P (E i) ≤ b) :
    L.P (fun ω => ∃ i ∈ S, E i ω) ≤ S.card * b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [L.impossible]
  | @insert i s hi ih =>
    have he : (fun ω => ∃ j ∈ insert i s, E j ω) =
        (fun ω => E i ω ∨ ∃ j ∈ s, E j ω) := by
      funext ω
      simp
    rw [he, card_insert_of_not_mem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (L.union_le _ _).trans (add_le_add (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj))))

/-- Finite uniform form of Lemma 7.2. The index set S ranges over cells
and fixed poor descriptions. The event bad may be defined by a fully
sample-dependent choice. Its only obligation is the pointwise witness
in cover, supplied in the paper by the representation and rank lemmas.
The representation is an input to this theorem. The later dyadic
specialization verifies the numerical inequalities under size and
capacity hypotheses. -/
theorem uniform {D : Type*} (S : Finset D) (desc : D → Description I V)
    (poor : ∀ i ∈ S, L.Poor a (desc i)) (bad : Ω → Prop)
    (cover : ∀ ω, bad ω → ∃ i ∈ S, L.joint a (desc i) ω) :
    L.P bad ≤ S.card * (a.ε + a.ε + (1 - a.δ) ^ a.B) :=
  (L.mono cover).trans
    (L.finite_union S (fun i => L.joint a (desc i)) _ (fun i hi => L.joint_bound a _ (poor i hi)))

/-- Union over the exact field layout from the manuscript. Invalid or
nonpoor codes may simply be omitted from S. -/
theorem uniform_coded {n Q : ℕ} (S : Finset (Coding.Code n Q))
    (desc : Coding.Code n Q → Description I V)
    (poor : ∀ i ∈ S, L.Poor a (desc i)) (bad : Ω → Prop)
    (cover : ∀ ω, bad ω → ∃ i ∈ S, L.joint a (desc i) ω) :
    L.P bad ≤ (Coding.count n Q:ℝ) * (a.ε + a.ε + (1 - a.δ) ^ a.B) := by
  have hsize : S.card ≤ Coding.count n Q := by
    have hinj : Set.InjOn (@Coding.pack n Q) (↑S) := fun _ _ _ _ h => Coding.pack_inj h
    rw [← card_image_of_injOn hinj]
    exact card_finset_fin_le _
  have hnonneg := pow_nonneg (sub_nonneg.mpr a.δ_le) a.B
  apply le_trans (L.uniform a S desc poor bad cover)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) (by linarith [a.ε_nonneg])

/-- If b trials have expected overflow count at least one, a block of b
independent trials has probability at most 1/2 of avoiding all overflows. -/
theorem block (b : ℕ) (hb : 1 ≤ b * a.δ) :
    2 * (1 - a.δ) ^ b ≤ 1 := by
  have hm : (1 + b * a.δ) * (1 - a.δ) ^ b ≤ 1 := by
    clear hb
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.cast_succ, pow_succ, mul_comm ((1-a.δ)^b), ← mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr a.δ_le) b)) ih
      have h := mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) b) zero_le_one)
        (mul_nonneg a.δ_nonneg a.δ_nonneg)
      linarith only [h]
  exact (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ 1 + b*a.δ)
    (pow_nonneg (sub_nonneg.mpr a.δ_le) b)).trans hm

theorem blocks (b j : ℕ) (hb : 1 ≤ b * a.δ) (hj : b*j ≤ a.B) :
    2 ^ j * (1 - a.δ) ^ a.B ≤ 1 := by
  have hp := pow_le_pow_of_le_one (sub_nonneg.mpr a.δ_le)
    (show 1 - a.δ ≤ 1 by linarith [a.δ_nonneg]) hj
  refine le_trans (mul_le_mul_of_nonneg_left hp (pow_nonneg (by norm_num) _)) ?_
  rw [pow_mul, ← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr a.δ_le) _))
    (block a b hb)

/-- Explicit high probability form. For any target exponent m, the
failure probability is at most 2^(-m) once the displayed finite size
conditions hold. The application must still verify these inequalities for
the asymptotic choices of n, N, Q, D, g, and construct the coded family. -/
theorem high_probability {n Q : ℕ} (S : Finset (Coding.Code n Q))
    (desc : Coding.Code n Q → Description I V)
    (poor : ∀ i ∈ S, L.Poor a (desc i)) (bad : Ω → Prop)
    (cover : ∀ ω, bad ω → ∃ i ∈ S, L.joint a (desc i) ω)
    (b j m : ℕ) (hb : 1 ≤ b * a.δ) (hj : b*j ≤ a.B)
    (htail : 2 ^ j * a.ε ≤ 1)
    (hsize : (2:ℝ)^m * Coding.count n Q * 3 ≤ 2^j) :
    2 ^ m * L.P bad ≤ 1 := by
  let u := a.ε + a.ε + (1 - a.δ) ^ a.B
  have hu : (2:ℝ)^j * u ≤ 3 := by
    unfold u
    linarith only [htail, blocks a b j hb hj]
  have h := L.uniform_coded a S desc poor bad cover
  have hp : (0:ℝ) < 2^j := pow_pos (by norm_num) _
  apply le_of_mul_le_mul_left _ hp
  calc
    (2:ℝ)^j * (2^m * L.P bad) ≤ 2^j * (2^m * (Coding.count n Q * u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num) _)) hp.le
    _ = 2^m * Coding.count n Q * (2^j * u) := by ring
    _ ≤ 2^m * Coding.count n Q * 3 :=
      mul_le_mul_of_nonneg_left hu (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
    _ ≤ 2^j * 1 := by simpa using hsize

end Law

/-! ## The manuscript thresholds

Here b is a block length giving overflow lower bound 1/b. The finite
application uses j blocks, so b*j is the cutoff for the number of heavy
bins. In the paper b can be taken near n^(1/400) and j near N^(1/4).
Using this cutoff avoids a square root with integer rounding. -/

/-- Numerical premises for the large-instance step. No hypothesis here
involves a probability of the event to be bounded. -/
structure Parameters where
  N : ℕ
  g : ℝ
  C : ℕ
  b : ℕ
  j : ℕ
  large : 10000 ≤ N
  g_ge : 1 ≤ g
  block : (100000000*g) ^ (C+1) ≤ b
  tail : j ≤ N / 2000
  few : b*j*C ≤ N / 200

namespace Parameters

variable (u : Parameters)

def q : ℝ := (100000000*u.g)⁻¹

theorem denom : 1 ≤ 100000000*u.g := by linarith [u.g_ge]
theorem denom_pos : 0 < 100000000*u.g := by linarith [u.denom]
theorem q_pos : 0 < u.q := inv_pos.mpr u.denom_pos
theorem unit : 100000000*u.g * u.q = 1 := mul_inv_cancel₀ u.denom_pos.ne'
theorem b_ge : (1:ℝ) ≤ u.b := (one_le_pow₀ u.denom).trans u.block

theorem q_small : 4 * (10*u.q) ≤ 1 := by
  linarith only [u.q_pos, u.unit, mul_le_mul_of_nonneg_right u.g_ge u.q_pos.le]

def scale : Scale where
  t := 10*u.q
  q := u.q
  δ := (u.b:ℝ)⁻¹
  ε := ((2:ℝ) ^ u.j)⁻¹
  nHits := u.N / 100
  k := u.N / 1000
  B := u.b * u.j
  C := u.C
  r := u.N / 10000
  t_pos := by linarith [u.q_pos]
  t_small := u.q_small
  q_nonneg := u.q_pos.le
  chunk_prob := by
    have h : 1 + 10*u.q ≤ 10 := by linarith [u.q_small]
    linarith only [mul_le_mul_of_nonneg_right h u.q_pos.le]
  δ_nonneg := inv_nonneg.mpr (Nat.cast_nonneg _)
  δ_le := inv_le_one_of_one_le₀ u.b_ge
  ε_nonneg := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  tail := by
    rw [le_mul_inv_iff₀ (pow_pos (by norm_num : (0:ℝ) < 2) _), ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have := u.large
    have := u.tail
    omega
  few := by
    have := u.few
    omega

theorem scaled_budget {f : ℝ} (hf : f ≤ 10*u.N*u.g) :
    4 * (10*u.scale.t) * f ≤ u.scale.r := by
  have hN := u.large
  have hR : (u.N:ℝ) ≤ ((u.N / 10000:ℕ):ℝ) * 25000 := by
    exact_mod_cast (show u.N ≤ u.N / 10000 * 25000 by omega)
  have hunit := congrArg (fun x : ℝ => x * u.N) u.unit
  dsimp only at hunit
  change 4 * (10*(10*u.q)) * f ≤ ((u.N / 10000:ℕ):ℝ)
  refine le_trans (mul_le_mul_of_nonneg_left hf (by linarith [u.q_pos])) ?_
  linarith only [hR, hunit]

theorem overflow_rate {c : ℕ} (hc : c ≤ u.C) :
    u.scale.δ ≤ u.scale.q ^ (c + 1) := by
  change (u.b:ℝ)⁻¹ ≤ (100000000*u.g)⁻¹ ^ (c+1)
  rw [inv_pow, inv_le_inv₀ (by linarith [u.b_ge]) (pow_pos u.denom_pos _)]
  exact (pow_le_pow_right₀ u.denom (Nat.succ_le_succ hc)).trans u.block

end Parameters

namespace Description

/-- The customers represented by the small classes in this cell. -/
def customers [DecidableEq V] (d : Description I V) := d.Z ∪ d.bins.biUnion d.U

/-- The pooled budget counts the exceptional vertices and all capacities. -/
def cost (d : Description I V) : ℝ := d.Z.card + ∑ i ∈ d.bins, (d.c i:ℝ)

end Description

namespace Law

variable [DecidableEq V] (L : Law V Ω) (u : Parameters) (d : Description I V)

/-- Convert the paper's single cost bound and the maximum atom condition. -/
theorem poor_of_cost
    (atom : ∀ v ∈ d.customers, 10000000*u.g * L.p v ≤ 1)
    (cost : d.cost < 10*u.N*u.g)
    (capacity : ∀ i ∈ d.bins, d.c i ≤ u.C) : L.Poor u.scale d where
  atom := by
    intro v hv
    have hv' : v ∈ d.customers := mem_union.mpr (hv.imp_right mem_biUnion.mpr)
    change L.p v ≤ 10*u.q
    apply le_of_mul_le_mul_left _ u.denom_pos
    linarith only [u.unit, atom v hv']
  budget := u.scaled_budget cost.le
  capacity := capacity
  exponent := fun i hi _ => u.overflow_rate (capacity i hi)

/-- Passing to a union is valid even if the exceptional set and bins
are not disjoint. Distinct rank bins are disjoint by construction. -/
theorem joint_of_hits (ω : Ω) (fit : L.fit d.U d.c d.bins ω)
    (too_many : u.N / 100 < L.hits d.customers ω) : L.joint u.scale d ω := by
  have he : L.hits d.customers ω + L.hits (d.Z ∩ d.bins.biUnion d.U) ω =
      L.hits d.Z ω + L.hits (d.bins.biUnion d.U) ω := sum_union_inter
  have hb : L.hits (d.bins.biUnion d.U) ω = ∑ i ∈ d.bins, L.hits (d.U i) ω :=
    sum_biUnion d.disjoint
  refine ⟨fit, ?_⟩
  change u.N / 100 < _
  omega

/-- Finite version of Lemma 7.2 with the paper's thresholds. The conclusion
is a bound of 2^(-m) for any desired failure exponent m satisfying size.
The remaining geometric obligation is a pointwise witness in the coded
family for each bad outcome. Numerical growth conditions are explicit in
Parameters and size, with no conditioning on the realized description. -/
theorem manuscript {n Q : ℕ} (S : Finset (Coding.Code n Q))
    (desc : Coding.Code n Q → Description I V)
    (atom : ∀ i ∈ S, ∀ v ∈ (desc i).customers, 10000000*u.g * L.p v ≤ 1)
    (cost : ∀ i ∈ S, (desc i).cost < 10*u.N*u.g)
    (capacity : ∀ i ∈ S, ∀ k ∈ (desc i).bins, (desc i).c k ≤ u.C)
    (bad : Ω → Prop)
    (cover : ∀ ω, bad ω → ∃ i ∈ S, L.fit (desc i).U (desc i).c (desc i).bins ω ∧
      u.N / 100 < L.hits (desc i).customers ω)
    (m : ℕ) (size : 2^m * Coding.count n Q * 3 ≤ 2^u.j) :
    2 ^ m * L.P bad ≤ 1 := by
  have hp : ∀ i ∈ S, L.Poor u.scale (desc i) :=
    fun i hi => L.poor_of_cost u _ (atom i hi) (cost i hi) (capacity i hi)
  have hc : ∀ ω, bad ω → ∃ i ∈ S, L.joint u.scale (desc i) ω := by
    intro ω h
    obtain ⟨i, hi, hfit, hh⟩ := cover ω h
    exact ⟨i, hi, L.joint_of_hits u _ ω hfit hh⟩
  apply L.high_probability u.scale S desc hp bad hc u.b u.j m
  · exact (mul_inv_cancel₀ (show (u.b:ℝ) ≠ 0 by linarith [u.b_ge])).symm.le
  · exact le_rfl
  · exact (mul_inv_cancel₀ (pow_pos (by norm_num : (0:ℝ) < 2) u.j).ne').le
  · exact_mod_cast size

end Law

/-! ## Explicit dyadic growth estimates

The interval 2^(400 d) ≤ n < 2^(400(d+1)) chooses a dyadic scale for
n^(1/400). The entropy bound below pays for *all* coded descriptions and
leaves an exponent 2^(d-1) for the failure estimate. -/

namespace Coding

theorem bits (n Q x : ℕ) (hn : n + 1 ≤ 2 ^ x) :
    count n Q * 3 ≤ 2 ^ (x + Q + x * (2*Q) + (Q*Q+Q) + 2) := by
  have hq : Q + 1 ≤ 2 ^ Q := Nat.lt_two_pow_self
  have he := Nat.pow_le_pow_left hn (2*Q)
  rw [← Nat.pow_mul] at he
  unfold count
  rw [Nat.pow_add _ _ 2, Nat.pow_add _ _ (Q*Q+Q), Nat.pow_add _ _ (x*(2*Q)), Nat.pow_add _ x Q]
  exact Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_succ_le hn) hq) he) le_rfl) (by decide)

private theorem growth_step {X Y p q z : ℕ} (hp : 0 < p)
    (h₁ : p*X ≤ q*Y) (h₂ : q ≤ p*2) (ih : 16*Y ≤ z) : 16*X ≤ z*2 := by
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    p * (16 * X) = 16 * (p * X) := Nat.mul_left_comm _ _ _
    _ ≤ 16 * (q * Y) := Nat.mul_le_mul_left 16 h₁
    _ ≤ 16 * (p * 2 * Y) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ h₂)
    _ = p * ((16 * Y) * 2) := by ring
    _ ≤ p * (z * 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)

set_option exponentiation.threshold 1024 in
/-- Elementary exponential dominance. This loose starting constant allows
an entirely integral induction, without a limiting argument. -/
theorem dominance {d a : ℕ} (hd : 512 ≤ d) (ha : a ≤ 4096) :
    16 * (a*d)^12 ≤ 2^d := by
  apply le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.mul_le_mul_right d ha) 12))
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have h : 32 * (4096*(d+1)) ≤ 33 * (4096*d) := by omega
    have h₁ := Nat.pow_le_pow_left h 12
    rw [Nat.mul_pow 32, Nat.mul_pow 33] at h₁
    have h₂ : 33^12 ≤ 32^12 * 2 := by decide
    rw [Nat.pow_succ 2 d]
    exact growth_step (show 0 < 32^12 by decide) h₁ h₂ ih

theorem size {d n Q : ℕ} (hd : 512 ≤ d)
    (hn : n < 2 ^ (400*(d+1))) (hQ : Q ≤ (512*d)^6) :
    2^(2^(d-1)) * count n Q * 3 ≤ 2^(2^d) := by
  let x := 512*d
  have hx : 1 ≤ x := by unfold x; omega
  have hn' : n+1 ≤ 2^x :=
    le_trans hn (Nat.pow_le_pow_right (by decide) (by unfold x; omega))
  have hq : Q ≤ x^6 := hQ
  have hxx : x ≤ x^6 := Nat.le_self_pow (by decide) _
  have hxq := Nat.mul_le_mul hxx hq
  have hqq := Nat.mul_le_mul hq hq
  have hsq : x^6 ≤ x^6 * x^6 := by simpa only [sq] using Nat.le_self_pow (n := 2) (by decide) (x^6)
  have he : x + Q + x * (2*Q) + (Q*Q+Q) + 2 ≤ 8 * x^12 := by
    rw [show x^12 = x^6 * x^6 by ring, show x*(2*Q) = 2*(x*Q) by ring]
    omega
  have hp : 2^(d-1) * 2 = 2^d := by
    rw [← Nat.pow_succ, show (d-1).succ = d by omega]
  have hdom : 16 * x^12 ≤ 2^d := dominance hd (by decide : 512 ≤ 4096)
  have hle : 2^(d-1) + (x + Q + x*(2*Q)+(Q*Q+Q)+2) ≤ 2^d := by omega
  rw [Nat.mul_assoc]
  refine le_trans (Nat.mul_le_mul_left _ (bits n Q x hn')) ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) hle

end Coding

/-- Dyadic hypotheses replacing real logarithms. The cap inequality
corresponds to (C+1) log₂(10^8 g) ≤ d with h an upper bound on log₂ g.
The bounds lower and upper locate n in the chosen dyadic interval. -/
structure Dyadic where
  n : ℕ
  N : ℕ
  Q : ℕ
  C : ℕ
  d : ℕ
  h : ℕ
  g : ℝ
  large : 512 ≤ d
  lower : 2^(400*d) ≤ n
  upper : n < 2^(400*(d+1))
  cells : n ≤ N^100
  labels : Q ≤ (512*d)^6
  g_ge : 1 ≤ g
  g_le : g ≤ 2^h
  cap : (27+h)*(C+1) ≤ d

namespace Dyadic

variable (u : Dyadic)

theorem coarse : 2^(4*u.d) ≤ u.N := by
  apply (Nat.pow_le_pow_iff_left (show (100:ℕ) ≠ 0 by decide)).mp
  rw [← Nat.pow_mul, show 4*u.d*100 = 400*u.d by ring]
  exact u.lower.trans u.cells

theorem block : (100000000*u.g)^(u.C+1) ≤ ((2^u.d:ℕ):ℝ) := by
  have hg : 100000000*u.g ≤ 2^(27+u.h) := by
    rw [pow_add]
    exact mul_le_mul (by norm_num) u.g_le (by linarith [u.g_ge]) (by norm_num)
  rw [Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (pow_le_pow_left₀ (by linarith [u.g_ge]) hg _) ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) u.cap

theorem large_pow : 10000 ≤ 2^u.d :=
  le_trans (show 10000 ≤ 2^14 by decide)
    (Nat.pow_le_pow_right (by decide) (le_trans (by decide) u.large))

theorem few : 2^u.d * 2^u.d * u.C ≤ u.N / 200 := by
  have hc : u.C ≤ u.d := by
    have h := u.cap
    rw [Nat.add_mul] at h
    omega
  have hC : u.C ≤ 2^u.d := hc.trans Nat.lt_two_pow_self.le
  have h200 : 200 ≤ 2^u.d := le_trans (by decide) u.large_pow
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 200)).mpr
  calc
    _ ≤ 2^u.d * 2^u.d * 2^u.d * 2^u.d :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hC) h200
    _ = 2^(4*u.d) := by rw [Nat.mul_comm 4, Nat.pow_mul]; ring
    _ ≤ _ := u.coarse

def parameters : Parameters where
  N := u.N
  g := u.g
  C := u.C
  b := 2^u.d
  j := 2^u.d
  large := u.large_pow.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans u.coarse)
  g_ge := u.g_ge
  block := u.block
  tail := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2000)).mpr
    have ht : 2000 ≤ 2^(3*u.d) := (le_trans (by decide : 2000 ≤ 10000) u.large_pow).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    refine (Nat.mul_le_mul_left _ ht).trans ?_
    rw [← Nat.pow_add, show u.d + 3*u.d = 4*u.d by ring]
    exact u.coarse
  few := u.few

end Dyadic

/-- Fixed-scale, exponentially small failure for any sample-dependent
bad event covered by the jointly constrained coded descriptions. The
bounds on g, C, Q and the witness construction remain explicit premises. -/
theorem Law.dyadic [DecidableEq V] (L : Law V Ω) (u : Dyadic)
    (S : Finset (Coding.Code u.n u.Q))
    (desc : Coding.Code u.n u.Q → Description I V)
    (atom : ∀ i ∈ S, ∀ v ∈ (desc i).customers, 10000000*u.g * L.p v ≤ 1)
    (cost : ∀ i ∈ S, (desc i).cost < 10*u.N*u.g)
    (capacity : ∀ i ∈ S, ∀ k ∈ (desc i).bins, (desc i).c k ≤ u.C)
    (bad : Ω → Prop)
    (cover : ∀ ω, bad ω → ∃ i ∈ S, L.fit (desc i).U (desc i).c (desc i).bins ω ∧
      u.N / 100 < L.hits (desc i).customers ω) :
    2 ^ (2^(u.d-1)) * L.P bad ≤ 1 :=
  L.manuscript u.parameters S desc atom cost capacity bad cover _
    (Coding.size u.large u.upper u.labels)


namespace Dyadic

/-- Bounding the logarithm of g via g ≤ L^12 and L ≤ 512d. -/
theorem g_small {d : ℕ} {g L : ℝ} (large : 2048 ≤ d) (hl : 0 ≤ L)
    (hl' : L ≤ 512*d) (hg : g ≤ L^12) : g ≤ 2^(d/4) := by
  have hd : 512 ≤ d/4 := by omega
  have hp := Coding.dominance hd (show 4096 ≤ 4096 by decide)
  have hbase : 512*d ≤ 4096*(d/4) := by omega
  have hexp := Nat.pow_le_pow_left hbase 12
  have hnat : (512*d)^12 ≤ 2^(d/4) := by omega
  apply le_trans hg
  apply le_trans (pow_le_pow_left₀ hl hl' 12)
  exact_mod_cast hnat

/-- Direct capacity arithmetic with K = 10^8. Here R stands for log(2g)
and h can be chosen as the ceiling of log₂ g. The cap premise is
C ≤ 1 + 4L/(K R) after multiplying by the positive denominator. -/
theorem cap_bound {d h C : ℕ} {L R : ℝ} (large : 2048 ≤ d)
    (hl : L ≤ 512*d) (hr : 1/2 ≤ R) (hh : (h:ℝ) ≤ 2*R)
    (hc : 100000000*R*((C:ℝ) - 1) ≤ 4*L) :
    (27 + min h (d/4))*(C+1) ≤ d := by
  let z := min h (d/4)
  have hz : 4*z ≤ d := by unfold z; omega
  by_cases h0 : C = 0
  · rw [h0, zero_add, mul_one]
    unfold z at hz
    omega
  have hz' : 4*(z:ℝ) ≤ d := by exact_mod_cast hz
  have hl' : (2048:ℝ) ≤ d := by exact_mod_cast large
  have hpos : (1:ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have hzr : (z:ℝ) ≤ 2*R := (Nat.cast_le.mpr (min_le_left _ _)).trans hh
  have hprod := mul_le_mul_of_nonneg_right
    (show (27 + z:ℝ) ≤ 56*R by linarith) (sub_nonneg.mpr hpos)
  have habs : (27+(z:ℝ))*(C+1) ≤ d := by
    linarith only [hprod, hl, hc, hz', hl']
  exact_mod_cast habs

/-- Bridge from the elementary size and log bounds in §7.2 to the
dyadic hypotheses used by Law.dyadic. With L = log n, R = log(2g)
and h = ceil(log₂ g), the assumptions on L, R and h are elementary
logarithm bounds. Deriving these facts for the actual log and ceiling
functions for the dyadic formulation is done in Gap.Parameters. -/
def ofBounds (n N Q C d h : ℕ) (L R g : ℝ)
    (large : 2048 ≤ d) (lower : 2^(400*d) ≤ n) (upper : n < 2^(400*(d+1)))
    (cells : n ≤ N^100) (hl : 0 ≤ L) (hl' : L ≤ 512*d)
    (hq : (Q:ℝ) < L^6 + 1) (hg : 1 ≤ g) (hg' : g ≤ L^12)
    (hr : 1/2 ≤ R) (hh : (h:ℝ) ≤ 2*R) (hpow : g ≤ 2^h)
    (hc : 100000000*R*((C:ℝ) - 1) ≤ 4*L) : Dyadic where
  n := n
  N := N
  Q := Q
  C := C
  d := d
  h := min h (d/4)
  g := g
  large := by omega
  lower := lower
  upper := upper
  cells := cells
  labels := by
    have hp : (Q:ℝ) < (512*d:ℝ)^6 + 1 :=
      lt_of_lt_of_le hq (add_le_add_right (pow_le_pow_left₀ hl hl' 6) 1)
    have hn : Q < (512*d)^6 + 1 := by exact_mod_cast hp
    omega
  g_ge := hg
  g_le := by
    rcases le_total h (d/4) with h₁ | h₂
    · rw [min_eq_left h₁]; exact hpow
    · rw [min_eq_right h₂]; exact g_small large hl hl' hg'
  cap := cap_bound large hl' hr hh hc

end Dyadic
end Gap.Occupancy
