import Gap.Reset
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Section 9, counting opportunities and restoring small classes

The finite inputs here are the visit counts after the discarded cells, the
already selected weighted permutations, and the scale inequalities. The
construction of a regular sample and the encoding of distinct customers as
units of transition weight are separate obligations.
-/

noncomputable section
namespace Gap.Assembly
open Reset

variable {I J R α : Type*}

/-- Every marked path family earns at most the total available reward. -/
theorem walk_upper {s : Finset α} {l : Tape α} {a z : α → α} {r : ℝ}
    (h : Walk s l a z r) : r ≤ total s l := by
  induction h with
  | nil => exact le_rfl
  | @cons _ _ _ t _ _ m hm _ _ _ ih =>
    exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hm
      (fun x _ _ => t.nonneg x)) ih

/-- Independent restoration for each interval/class pair. Both the alphabet size
and the number of positions can vary with i. -/
theorem parallel [Fintype I] (q : I → ℕ) (l : ∀ i, Tape (Fin (q i)))
    {B P : ℝ} (hB : 0 ≤ B)
    (small : ∀ i, (10:ℝ) ^ q i ≤ P)
    (step : ∀ i, ∀ t ∈ l i, (∑ x, t.w x) ≤ B) :
    ∃ r : I → ℝ, (∀ i, Walk Finset.univ (l i) id id (r i)) ∧
      (∑ i, total Finset.univ (l i)) / 2 - Fintype.card I * (P * B) ≤ ∑ i, r i ∧
      (∑ i, r i) ≤ ∑ i, total Finset.univ (l i) := by
  have each (i : I) : ∃ r, Walk Finset.univ (l i) id id r ∧
      total Finset.univ (l i) ≤ 2 * (r + P * B) := by
    have hv : Valid Finset.univ (l i) B :=
      fun t ht => ⟨fun _ => by simp, step i t ht⟩
    obtain ⟨r, w, e⟩ := restore hB hv
    rw [Finset.card_fin] at e
    exact ⟨r, w, by linarith [mul_le_mul_of_nonneg_right (small i) hB]⟩
  let r := fun i => Classical.choose (each i)
  have hw : ∀ i, Walk Finset.univ (l i) id id (r i) :=
    fun i => (Classical.choose_spec (each i)).1
  refine ⟨r, hw, ?_, Finset.sum_le_sum (fun i _ => walk_upper (hw i))⟩
  have h : (∑ i, total Finset.univ (l i)) ≤ ∑ i, 2 * (r i + P * B) :=
    Finset.sum_le_sum fun i _ => (Classical.choose_spec (each i)).2
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h
  linarith

theorem fiber_count [Fintype I] [Fintype J] [DecidableEq J] (f : I → J) {K : ℝ}
    (cap : ∀ j, ((Finset.univ.filter fun i => f i = j).card : ℝ) ≤ K) :
    (Fintype.card I : ℝ) ≤ Fintype.card J * K := by
  have h : (∑ j : J, ∑ i : I with f i = j, (1:ℝ)) ≤ ∑ _j : J, K := by
    apply Finset.sum_le_sum
    intro j _
    simpa using cap j
  rw [Finset.sum_fiberwise] at h
  simpa using h

/-- A dyadic choice of the common bound P. L can be the integer binary
logarithm of n. The condition on D*L is weaker than the large constant
times log(2g) used in the paper. -/
def dyadic (L : ℕ) : ℝ := 2 ^ (L / 1000)

theorem exp_cap {q L : ℕ} {D : ℝ} (long : 8000 ≤ L) (pos : 0 < D)
    (scale : 32000 ≤ D * L) (small : (q : ℝ) ≤ 1 + 4/D) :
    (10:ℝ)^q ≤ dyadic L := by
  have ratio : 4/D ≤ (L : ℝ)/8000 := (div_le_iff₀ pos).mpr (by linarith)
  have lg : (8000:ℝ) ≤ L := by exact_mod_cast long
  have bound : 4000 * (q : ℝ) ≤ L := by linarith
  have nat : 4000*q ≤ L := by exact_mod_cast bound
  calc
    _ ≤ ((2:ℝ)^4)^q := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (2:ℝ)^(4*q) := (pow_mul _ _ _).symm
    _ ≤ dyadic L := pow_le_pow_right₀ (by norm_num) (by omega : 4*q ≤ L/1000)

theorem dyadic_bound {n : ℕ} (hn : n ≠ 0) :
    dyadic (Nat.log 2 n) ^ 1000 ≤ (n : ℝ) := by
  unfold dyadic
  rw [← pow_mul]
  have h := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.div_mul_le_self (Nat.log 2 n) 1000)).trans (Nat.pow_log_le_self 2 hn)
  exact_mod_cast h

variable [Fintype I] [Fintype J] [Fintype R] [DecidableEq J] [DecidableEq R]

/-- I indexes small classes within stable intervals J within regions R.
The finite scale test suffices to make the total loss at most Mg/32.
Here P stands for the common exponential bound, e.g. n^(1/1000). -/
theorem loss {M N Q P g : ℝ} (hM : 0 ≤ M) (hN : 0 < N) (hQ : 0 ≤ Q)
    (hP : 0 ≤ P) (hg : 0 ≤ g) (interval : I → J) (region : J → R)
    (regions : (Fintype.card R : ℝ) ≤ 3 * M / N^2)
    (intervals : ∀ r, ((Finset.univ.filter fun j => region j = r).card : ℝ) ≤ 2*Q^2+1)
    (classes : ∀ j, ((Finset.univ.filter fun i => interval i = j).card : ℝ) ≤ Q)
    (scale : 960 * (2*Q^2 + 1) * Q * P ≤ N) :
    (Fintype.card I : ℝ) * (P * (10*N*g)) ≤ M*g/32 := by
  have hit := (fiber_count interval classes).trans
    (mul_le_mul_of_nonneg_right (fiber_count region intervals) hQ)
  have size := hit.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right regions (by positivity : 0 ≤ 2*Q^2+1)) hQ)
  calc
    _ ≤ 3*M / N^2 * (2*Q^2+1) * Q * (P*(10*N*g)) :=
      mul_le_mul_of_nonneg_right size (by positivity)
    _ = 960 * (2*Q^2 + 1) * Q * P * (M*g/(32*N)) := by field_simp; ring
    _ ≤ N * (M*g/(32*N)) := mul_le_mul_of_nonneg_right scale (by positivity)
    _ = M*g/32 := by field_simp; ring

/-- Aggregate hypotheses on visits, after removing the change cells. The
window count is the number of complete groups of 100 in the large classes.
The three cell counts cover long, rich and poor cells respectively. -/
structure Counts (M N Q : ℝ) where
  nLong : ℝ
  nRich : ℝ
  nPoor : ℝ
  windows : ℝ
  long : ℝ
  large : ℝ
  rich : ℝ
  poor : ℝ
  nl : 0 ≤ nLong
  nr : 0 ≤ nRich
  np : 0 ≤ nPoor
  cells : nLong + nRich + nPoor ≤ 2*M/N
  remain : M/3 ≤ long + large + rich + poor
  long_cap : long ≤ nLong * (4*N)
  rich_cap : rich ≤ nRich * (4*N)
  occupancy : poor ≤ nPoor * (N/100)
  window_loss : large ≤ 100*windows + 99*Q*(2*M/N)

/-- The three alternatives with quantitative selected weights, before restoring.
The window alternative supplies the threshold required in Section 5. -/
theorem trichotomy {M N Q g : ℝ} (hM : 0 ≤ M) (hN : 0 < N) (hg : 0 ≤ g)
    (wide : 3000 * Q ≤ N) (d : Counts M N Q) :
    (M*g/5 ≤ d.nLong * (10*N*g) ∧ d.nLong * (10*N*g) ≤ 20*M*g) ∨
    M/10000 ≤ d.windows ∨
    (5*M*g/16 ≤ d.nRich * (10*N*g) ∧ d.nRich * (10*N*g) ≤ 20*M*g) := by
  have size := (le_div_iff₀ hN).mp d.cells
  have total : (d.nLong + d.nRich + d.nPoor)*N*g ≤ 2*M*g :=
    mul_le_mul_of_nonneg_right size hg
  have uL := mul_nonneg d.nl (mul_nonneg hN.le hg)
  have uR := mul_nonneg d.nr (mul_nonneg hN.le hg)
  have uP := mul_nonneg d.np (mul_nonneg hN.le hg)
  by_cases hl : M/12 ≤ d.long
  · have e := mul_le_mul_of_nonneg_right (hl.trans d.long_cap) hg
    exact Or.inl ⟨by linarith [mul_nonneg hM hg], by linarith⟩
  right
  by_cases hw : M/12 ≤ d.large
  · have bound : 99*Q*(2*M/N) ≤ 198*M/3000 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hN).mpr
      linarith [mul_le_mul_of_nonneg_right wide hM]
    exact Or.inl (by linarith [d.window_loss])
  have poor : d.poor ≤ M/50 := by
    linarith [d.occupancy, mul_nonneg d.nl hN.le, mul_nonneg d.nr hN.le]
  have rich : M/8 ≤ d.rich := by linarith [d.remain]
  have e := mul_le_mul_of_nonneg_right (rich.trans d.rich_cap) hg
  exact Or.inr ⟨by linarith, by linarith⟩

/-- Assemble case (3) under the finite scale test. The selected weights sum
to exactly 10Ng for each rich cell, distributed arbitrarily across tapes. -/
theorem rich_restoration {M N Q P g : ℝ} (hM : 0 ≤ M) (hN : 0 < N) (hQ : 0 ≤ Q)
    (hP : 0 ≤ P) (hg : 0 ≤ g) (interval : I → J) (region : J → R)
    (regions : (Fintype.card R : ℝ) ≤ 3 * M / N^2)
    (intervals : ∀ r, ((Finset.univ.filter fun j => region j = r).card : ℝ) ≤ 2*Q^2+1)
    (classes : ∀ j, ((Finset.univ.filter fun i => interval i = j).card : ℝ) ≤ Q)
    (scale : 960 * (2*Q^2+1) * Q * P ≤ N)
    (q : I → ℕ) (l : ∀ i, Tape (Fin (q i))) (small : ∀ i, (10:ℝ)^q i ≤ P)
    (step : ∀ i, ∀ t ∈ l i, (∑ x, t.w x) ≤ 10*N*g)
    (lower : 5*M*g/16 ≤ ∑ i, total Finset.univ (l i))
    (upper : (∑ i, total Finset.univ (l i)) ≤ 20*M*g) :
    ∃ r : I → ℝ, (∀ i, Walk Finset.univ (l i) id id (r i)) ∧
      M*g/8 ≤ ∑ i, r i ∧ (∑ i, r i) ≤ 20*M*g := by
  obtain ⟨r, hw, hlo, hhi⟩ := parallel q l (by positivity : 0 ≤ 10*N*g) small step
  have he := loss hM hN hQ hP hg interval region regions intervals classes scale
  exact ⟨r, hw, by linarith, hhi.trans upper⟩

/-- The service alternatives after restoration. The first two need only the
counts. For the third, the selected customers must already be represented by
the local transition weights. The output concerns reward and endpoint labels.
Metric realization and shortcutting are separate. -/
theorem service_alternatives {M N Q P g : ℝ} (hM : 0 ≤ M) (hN : 0 < N)
    (hQ : 0 ≤ Q) (hP : 0 ≤ P) (hg : 0 ≤ g) (wide : 3000*Q ≤ N)
    (d : Counts M N Q) (interval : I → J) (region : J → R)
    (regions : (Fintype.card R : ℝ) ≤ 3*M/N^2)
    (intervals : ∀ r, ((Finset.univ.filter fun j => region j = r).card : ℝ) ≤ 2*Q^2+1)
    (classes : ∀ j, ((Finset.univ.filter fun i => interval i = j).card : ℝ) ≤ Q)
    (scale : 960 * (2*Q^2+1) * Q * P ≤ N)
    (q : I → ℕ) (l : ∀ i, Tape (Fin (q i))) (small : ∀ i, (10:ℝ)^q i ≤ P)
    (step : ∀ i, ∀ t ∈ l i, (∑ x, t.w x) ≤ 10*N*g)
    (selected : (∑ i, total Finset.univ (l i)) = d.nRich * (10*N*g)) :
    (M*g/8 ≤ d.nLong * (10*N*g) ∧ d.nLong * (10*N*g) ≤ 20*M*g) ∨
    M/10000 ≤ d.windows ∨
    ∃ r : I → ℝ, (∀ i, Walk Finset.univ (l i) id id (r i)) ∧
      M*g/8 ≤ ∑ i, r i ∧ (∑ i, r i) ≤ 20*M*g := by
  rcases trichotomy hM hN hg wide d with ⟨lo, hi⟩ | hw | ⟨lo, hi⟩
  · exact Or.inl ⟨by linarith [mul_nonneg hM hg], hi⟩
  · exact Or.inr (Or.inl hw)
  · rw [← selected] at lo hi
    exact Or.inr (Or.inr (rich_restoration hM hN hQ hP hg interval region
      regions intervals classes scale q l small step lo hi))

section Cells
variable {A B C H : Type*}

/-- Sum a per-cell cap across the cells of one type. -/
theorem sum_cap [Fintype A] {v : A → ℕ} {b : ℝ} (h : ∀ i, (v i : ℝ) ≤ b) :
    (∑ i, (v i : ℝ)) ≤ Fintype.card A * b := by
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => h i) : (∑ i, (v i : ℝ)) ≤ ∑ _i : A, b)

/-- H indexes all large track visits, one index per track and cell. At most
99 sampled customers per index are left over when cutting windows. -/
theorem windows_count [Fintype H] (v : H → ℕ) :
    (∑ i, (v i : ℝ)) ≤ 100 * (∑ i, ((v i / 100 : ℕ) : ℝ)) + 99 * Fintype.card H := by
  have each (i : H) : (v i : ℝ) ≤ 100 * ((v i / 100 : ℕ) : ℝ) + 99 := by
    have h : v i ≤ 100 * (v i / 100) + 99 := by omega
    exact_mod_cast h
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at e
  linarith

/-- Build the numerical input to the trichotomy from natural-valued visit
counts on long cells A, rich cells B, poor cells C, and large visits H.
For ordinary cells, the counts on B and C refer only to small classes. -/
def Counts.of_cells [Fintype A] [Fintype B] [Fintype C] [Fintype H]
    {M N Q : ℝ} (a : A → ℕ) (b : B → ℕ) (c : C → ℕ) (w : H → ℕ)
    (cells : (Fintype.card A : ℝ) + Fintype.card B + Fintype.card C ≤ 2*M/N)
    (tracks : (Fintype.card H : ℝ) ≤ Q*(2*M/N))
    (remain : M/3 ≤ (∑ i, (a i : ℝ)) + (∑ i, (w i : ℝ)) +
      (∑ i, (b i : ℝ)) + (∑ i, (c i : ℝ)))
    (long : ∀ i, (a i : ℝ) ≤ 4*N) (rich : ∀ i, (b i : ℝ) ≤ 4*N)
    (poor : ∀ i, (c i : ℝ) ≤ N/100) : Counts M N Q where
  nLong := Fintype.card A
  nRich := Fintype.card B
  nPoor := Fintype.card C
  windows := ∑ i, ((w i / 100 : ℕ) : ℝ)
  long := ∑ i, (a i : ℝ)
  large := ∑ i, (w i : ℝ)
  rich := ∑ i, (b i : ℝ)
  poor := ∑ i, (c i : ℝ)
  nl := Nat.cast_nonneg _
  nr := Nat.cast_nonneg _
  np := Nat.cast_nonneg _
  cells := cells
  remain := remain
  long_cap := sum_cap long
  rich_cap := sum_cap rich
  occupancy := sum_cap poor
  window_loss := by linarith [windows_count w]

end Cells
end Gap.Assembly
