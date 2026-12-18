import Gap.Geometry
import Gap.Occupancy
import Gap.RankBins

/-!
# Occupancy at the batch parameters

At the indicated cutoff, the dyadic occupancy estimates apply to the
actual product instance. We use the integer logarithm and the diameter
from the local geometric target. The final theorem ranges over a fixed
family of coded poor cells on the finite customer space of the batch.
-/
noncomputable section
namespace Gap.Target.Input

open Gap.Model Gap.Occupancy
variable {I : Instance ℕ} {o : ℕ} {s : List ℕ} {T L k : ℝ} {g : ℕ}

abbrev logN (I : Instance ℕ) := Nat.log 2 I.vertices.length
abbrev blockLog (I : Instance ℕ) := logN I / 400
abbrev labels (I : Instance ℕ) := (logN I)^6
abbrev Code (I : Instance ℕ) := Coding.Code I.vertices.length (labels I)

private theorem unit_log (g : ℕ) : 1 ≤ u g := by
  unfold u
  exact_mod_cast (show 1 ≤ 1 + Nat.log 2 g by omega)

theorem diameter_pos (h : Input I o s T L k g) : 0 < diameter L g := by
  have hL : 0 < L := by linarith [h.growth]
  have hu : 0 < u g := by linarith [unit_log g]
  unfold diameter
  positivity

/-- Finite search for the largest admissible number of labels. The
upper search limit follows from the denominator in the diameter. -/
def cap (I : Instance ℕ) (L : ℝ) (g : ℕ) : ℕ :=
  Nat.findGreatest (fun c => (c:ℝ) ≤ 1 + 4/diameter L g) (logN I + 1)

/-- This characterizes the floor of the real small-class cutoff exactly. -/
theorem le_cap_iff (h : Input I o s T L k g) (c : ℕ) :
    c ≤ cap I L g ↔ (c:ℝ) ≤ 1 + 4/diameter L g := by
  have hd := h.diameter_pos
  have hL : 0 < L := by linarith [h.growth]
  have hu : 4/diameter L g ≤ L := by
    rw [div_le_iff₀ hd, diameter, mul_div_cancel₀ _ hL.ne']
    linarith [unit_log g]
  have hbound : 1 + 4/diameter L g ≤ ((logN I + 1 : ℕ):ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    change 1 + 4/diameter L g ≤ (Nat.log 2 I.vertices.length:ℝ) + 1
    rw [← h.log]
    linarith
  have he : (cap I L g:ℝ) ≤ 1 + 4/diameter L g :=
    Nat.findGreatest_spec (P := fun c => (c:ℝ) ≤ 1 + 4/diameter L g)
      (Nat.zero_le _) (by simp; positivity)
  exact ⟨fun hc => (Nat.cast_le.mpr hc).trans he,
    fun hc => Nat.le_findGreatest (Nat.cast_le.mp (hc.trans hbound)) hc⟩

theorem cap_diameter (h : Input I o s T L k g) :
    100000000 * u g * ((cap I L g:ℝ) - 1) ≤ 4*L := by
  have hc := (h.le_cap_iff _).mp le_rfl
  have hL : 0 < L := by linarith [h.growth]
  have hw : (cap I L g:ℝ) - 1 ≤ 4/diameter L g := by linarith
  rw [le_div_iff₀ h.diameter_pos, diameter, ← mul_div_assoc, div_le_iff₀ hL] at hw
  linarith only [hw]

theorem block_large (h : Input I o s T L k g) (hl : 819200 ≤ L) :
    2048 ≤ blockLog I := by
  rw [h.log] at hl
  have hb : 819200 ≤ logN I := by exact_mod_cast hl
  unfold blockLog
  omega

theorem log_bound (h : Input I o s T L k g) (hl : 819200 ≤ L) :
    logN I ≤ 512 * blockLog I := by
  have := h.block_large hl
  unfold blockLog at *
  omega

theorem size_lower (h : Input I o s T L k g) : 2 ^ (400 * blockLog I) ≤ I.vertices.length := by
  have hn : I.vertices.length ≠ 0 := by
    intro he
    have ho := h.depot
    rw [List.length_eq_zero_iff.mp he] at ho
    simp at ho
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 400 * blockLog I ≤ logN I by unfold blockLog; omega)).trans
    (Nat.pow_log_le_self 2 hn)

theorem size_upper (I : Instance ℕ) : I.vertices.length < 2^(400 * (blockLog I + 1)) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) I.vertices.length).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold blockLog logN; omega))

/-- Concrete choice of all the exponents for the occupancy theorem. -/
def occupancy (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (N : ℕ) (hn : I.vertices.length ≤ N^100) : Gap.Occupancy.Dyadic :=
  Gap.Occupancy.Dyadic.ofBounds I.vertices.length N (labels I) (cap I L g)
    (blockLog I) (1 + Nat.log 2 g) L (u g) g
    (h.block_large hl) h.size_lower (size_upper I) hn (by linarith)
    (by rw [h.log]; exact_mod_cast h.log_bound hl)
    (by rw [h.log, labels, Nat.cast_pow]; unfold logN; linarith)
    (by exact_mod_cast h.positive) h.small (by linarith [unit_log g])
    (by change u g ≤ 2*u g; linarith [unit_log g])
    (by
      have hw : g ≤ 2^(1 + Nat.log 2 g) := by
        rw [Nat.add_comm]
        exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) g).le
      exact_mod_cast hw)
    h.cap_diameter

/-- The elementary polynomial-versus-exponential estimate also controls
the size of a single customer atom. -/
theorem relative_scale (h : Input I o s T L k g) (hl : 819200 ≤ L) :
    10000000 * (g:ℝ) ≤ T := by
  have hd := h.block_large hl
  have hx := h.log_bound hl
  have hpoly := Coding.dominance (d := blockLog I) (by omega)
    (a := 512) (by decide)
  have hq : (logN I)^12 ≤ 2^(blockLog I) :=
    (Nat.pow_le_pow_left hx 12).trans (by omega)
  have hg : g ≤ (logN I)^12 := by
    have hh := h.small
    rw [h.log] at hh
    exact_mod_cast hh
  have hg' := hg.trans hq
  have hl' := (Nat.le_self_pow (n := 12) (by decide) (logN I)).trans hq
  have hnum : (10000000*g)^3 * logN I ≤ I.vertices.length := by
    calc
      (10000000*g)^3 * logN I ≤ (2^24 * 2^(blockLog I))^3 * 2^(blockLog I) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul (by decide) hg') 3) hl'
      _ = 2^((24 + blockLog I)*3 + blockLog I) := by
        rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2^(400 * blockLog I) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := h.size_lower
  have hr : (10000000 * (g:ℝ))^3 * L ≤ (I.vertices.length:ℝ) := by
    rw [h.log]
    exact_mod_cast hnum
  apply (pow_le_pow_iff_left₀ (by positivity) (by linarith [h.large] : 0 ≤ T)
    (by decide : (3:ℕ) ≠ 0)).mp
  exact le_of_mul_le_mul_right (hr.trans h.size) (by linarith)

theorem atom (h : Input I o s T L k g) (hl : 819200 ≤ L) {v : ℕ} (hv : v ∈ s) :
    10000000 * (g:ℝ) * (law I).p v ≤ 1 := by
  have hk : 0 < k := by linarith [h.lower, h.large]
  rw [actual_p I (h.clients hv)]
  refine le_trans (mul_le_mul_of_nonneg_left (h.band v hv).2 (by positivity)) ?_
  rw [mul_one_div, div_le_iff₀ hk, one_mul]
  exact (h.relative_scale hl).trans h.lower

private theorem failure {d : ℕ} {p : ℝ} (hd : 512 ≤ d) (hp : 0 ≤ p)
    (h : (2:ℝ) ^ (2^(d-1)) * p ≤ 1) : p ≤ 1/16 := by
  have h4 : 4 ≤ 2^(d-1) :=
    le_trans (show 4 ≤ 2^2 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have h16 : (16:ℝ) ≤ 2^(2^(d-1)) := by
    rw [show (16:ℝ) = 2^4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) h4
  linarith only [(mul_le_mul_of_nonneg_right h16 hp).trans h]

/-- Direct specialization for arbitrary descriptions on the original
customer identifiers. They need only cover the bad event pointwise. -/
theorem uniform {A : Type} (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (N : ℕ) (hn : I.vertices.length ≤ N^100) (codes : Finset (Code I))
    (D : Code I → Description A ℕ) (sub : ∀ i ∈ codes, ∀ v ∈ (D i).customers, v ∈ s)
    (poor : ∀ i ∈ codes, (D i).cost < 10*N*(g:ℝ))
    (small : ∀ i ∈ codes, ∀ j ∈ (D i).bins, ((D i).c j:ℝ) ≤ 1 + 4/diameter L g)
    (bad : List ℕ → Prop)
    (cover : ∀ w, bad w → ∃ i ∈ codes, (law I).fit (D i).U (D i).c (D i).bins w ∧
      N / 100 < (law I).hits (D i).customers w) :
    prob I.p I.vertices bad ≤ 1/16 := by
  let a := h.occupancy hl N hn
  apply failure a.large (prob_nonneg I bad)
  exact (law I).dyadic a codes D
    (fun i hi v hv => h.atom hl (sub i hi v hv)) poor
    (fun i hi j hj => (h.le_cap_iff _).mpr (small i hi j hj)) bad cover

/-! ## Rank families in the actual product model

Family uses a finite ambient space. Its customers here are the elements of
the batch s, and the outcome is the original sample list on the entire
instance. Restricting the available coordinates preserves independence.
-/

open Gap.RankGeometry
open scoped Classical

abbrev Customer (s : List ℕ) := ↥s.toFinset

def onBatch (I : Instance ℕ) (s : List ℕ) : Law (Customer s) (List ℕ) where
  X v := trial v.val
  P := (law I).P
  nonneg := (law I).nonneg
  sure := (law I).sure
  mono := (law I).mono
  union_le := (law I).union_le
  compl := (law I).compl
  indep := by
    intro A B E F hd he hf
    have hd' : Disjoint (A.image Subtype.val) (B.image Subtype.val) :=
      (Finset.disjoint_image Subtype.val_injective).mpr hd
    apply (law I).indep hd'
    · intro w w' hw
      exact he w w' (fun v hv => hw _ (Finset.mem_image_of_mem _ hv))
    · intro w w' hw
      exact hf w w' (fun v hv => hw _ (Finset.mem_image_of_mem _ hv))

theorem onBatch_hits (I : Instance ℕ) (s : List ℕ) (A : Finset (Customer s)) (w : List ℕ) :
    (onBatch I s).hits A w = (A.filter (fun v => v.val ∈ w)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp [Law.hits, onBatch, trial]

def batchMetric (I : Instance ℕ) (s : List ℕ) (x y : Customer s) := I.D.d x.val y.val

theorem directed (I : Instance ℕ) (s : List ℕ) : Tracks.Metric (batchMetric I s) :=
  ⟨fun x => I.D.self x.val, fun x y => I.D.pos x.val y.val,
    fun x y z => I.D.tri x.val y.val z.val⟩

/-- The §7.2 failure probability is bounded by 1/16 for any fixed
coded collection of poor stable cells. The rank descriptions, budgets,
simultaneous fit, and union bound are all obtained from the family data.
Gap.Encoding proves a uniform version by constructing the codes and
showing that the admissible visits satisfy the bound. -/
theorem coded_occupancy {A : Type} [Fintype A] (h : Input I o s T L k g)
    (hl : 819200 ≤ L) (N : ℕ) (hn : I.vertices.length ≤ N^100)
    (codes : Finset (Code I)) (B : ↥codes → Family A (Customer s))
    (S : ↥codes → Finset A) (τ : ℝ)
    (short : ∀ i x y, batchMetric I s x y ≤ τ → (B i).c.short x y)
    (distinct : ∀ i, ∀ j ∈ S i, ∀ l ∈ S i, j ≠ l →
      ¬ Tracks.Same (Tracks.steps (B i).cells) (B i).m (B i).j j l)
    (small : ∀ i, ∀ j ∈ S i,
      (Fintype.card {l : A // ((B i).rebase j).member l} : ℝ) ≤ 1 + 4/diameter L g)
    (poor : ∀ i, (∑ j ∈ S i, ((B i).rebase j).value) < 10*N*(g:ℝ)) :
    prob I.p I.vertices (fun w => ∃ i,
      (B i).Sample (batchMetric I s) τ (fun v => v.val ∈ w) ∧
      N/100 < (((B i).covered (S i)).filter (fun v => v.val ∈ w)).card) ≤ 1/16 := by
  let a := h.occupancy hl N hn
  let M := onBatch I s
  have reps : ∀ i, (B i).Representatives (S i) a.parameters.C :=
    fun i => ⟨distinct i, fun j hj => (h.le_cap_iff _).mpr (small i j hj)⟩
  have hatom : ∀ i, ∀ v ∈ (B i).covered (S i), 10000000*a.parameters.g * M.p v ≤ 1 :=
    fun _ v _ => h.atom hl (List.mem_toFinset.mp v.property)
  have bound := Family.coded_occupancy M a.parameters codes B S (directed I s)
    short reps hatom poor (2^(a.d-1)) (Coding.size a.large a.upper a.labels)
  refine le_trans (M.mono ?_) (failure a.large (M.nonneg _) bound)
  rintro w ⟨i, hv, hh⟩
  refine ⟨i, ?_, ?_⟩
  · change (B i).Sample (batchMetric I s) τ (fun v => trial v.val w = true)
    simpa only [trial, decide_eq_true_eq] using hv
  · rw [show M = onBatch I s from rfl, onBatch_hits]
    exact hh

end Gap.Target.Input
