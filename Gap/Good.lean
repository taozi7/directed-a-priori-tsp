import Gap.Encoding
import Gap.HeavyBlocks
import Gap.Ordered
import Gap.Cells
import Gap.CellTail

/-!
# Regular samples after excluding both occupancy failures

The network encoding is applied to the same sample that selects the
reference tour. For a fixed ordered partition and cell construction, the
integer capacities therefore apply to every represented set of visits at
once. There is no independence assumption between the three good events.
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows Gap.Target.Input
variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k t : ℝ}
  {g N : ℕ} {b : ℕ → ℕ}

def members (c : Cells I s b N) (a : Fin I.vertices.length) (v : Customer s) :=
  v.val ∈ c.cell a.val

def Overflow (c : Cells I s b N) (w : List ℕ) : Prop :=
  ∃ i ∈ c.used, 4*N < (law I).hits (c.cell i) w

def Excess (h : Input I o s T L k g) (c : Cells I s b N) (t : ℝ) (w : List ℕ) : Prop :=
  ∃ D : Encoding.Record (Customer s) I.vertices.length (labels I),
    Encoding.Actual I s N L g (Encoding.batchCatalogue I s h.clients (members c)) t D ∧
    ∃ v, Encoding.Visits I s t D w v ∧ N / 100 < (Encoding.selected D v).length

structure Good (h : Input I o s T L k g) (c : Cells I s b N) (t : ℝ) (w : List ℕ) : Prop where
  regular : Regular I o s L b w
  cap : ¬ Overflow c w
  simultaneous : ¬ Excess h c t w

/-- A uniform finite lower bound for the common event. -/
theorem good_probability (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (c : Cells I s b N) (sc : CutScale I.vertices.length L (mass I.p s) k g N t)
    (hb : mean I.p I.vertices (fun w => (Tracks.decreases b 0 (tour I o s w) : ℝ))
      ≤ L^5 / 16) :
    1/2 ≤ prob I.p I.vertices (Good h c t) := by
  let μ := law I
  have h₁ : 5/8 ≤ μ.P (Regular I o s L b) := regular_probability h (regular_scale h hl).1 b hb
  have h₂ : μ.P (Overflow c) ≤ 1/16 :=
    CellTail.product_cells I c.used c.cell sc.large sc.cover c.size (fun i _ => c.cell_bound i)
  have h₃ : μ.P (Excess h c t) ≤ 1/16 :=
    Encoding.visits_batch h hl N sc.cover (members c) t
  have h₄ : μ.P (Regular I o s L b) ≤ μ.P (Good h c t) +
      (μ.P (Overflow c) + μ.P (Excess h c t)) := by
    refine le_trans (μ.mono (F:=fun w => Good h c t w ∨ Overflow c w ∨ Excess h c t w) ?_)
      ((μ.union_le _ _).trans (add_le_add le_rfl (μ.union_le _ _)))
    intro w reg
    by_cases a : Overflow c w
    · exact .inr (.inl a)
    by_cases d : Excess h c t w
    · exact .inr (.inr d)
    exact .inl ⟨reg,a,d⟩
  change 1/2 ≤ μ.P _
  linarith only [h₁,h₂,h₃,h₄]

variable {h : Input I o s T L k g} {c : Cells I s b N}

theorem Good.occupancy (ok : Good h c t w)
    {D : Encoding.Record (Customer s) I.vertices.length (labels I)}
    (poor : Encoding.Actual I s N L g (Encoding.batchCatalogue I s h.clients (members c)) t D)
    {v : Fin D.len.val → List (Customer s)} (visits : Encoding.Visits I s t D w v) :
    (Encoding.selected D v).length ≤ N / 100 :=
  le_of_not_gt fun bad => ok.simultaneous ⟨D,poor,v,visits,bad⟩

theorem Good.cell_cap (ok : Good h c t w) (i : ℕ) (hi : i ∈ c.used) :
    ((c.cell i).filter (fun v => v ∈ w)).card ≤ 4*N := by
  rw [← Encoding.model_hits I]
  exact le_of_not_gt fun bad => ok.cap ⟨i,hi,bad⟩

def lightTour (I : Instance ℕ) (o : ℕ) (s w : List ℕ) (b : ℕ → ℕ) (A : Finset ℕ) :=
  (tour I o s w).filter fun x => !decide (b x ∈ A)

/-- A family of ordered runs ready to split into regions. -/
structure Runs (c : Cells I s b N) (o : ℕ) (w : List ℕ) (M : ℝ)
    (rs : List (List ℕ)) : Prop where
  covers : rs.flatten = lightTour I o s w b c.heavy
  short : walk I.D o rs.flatten o ≤ 4
  nd : rs.flatten.Nodup
  order : ∀ r ∈ rs, r ≠ [] ∧ Tracks.ordered c.index r
  size : rs.length ≤ labels I
  many : 3*M/8 ≤ rs.flatten.length
  in_cell : ∀ v ∈ rs.flatten, v ∈ c.cell (c.index v) ∧ v ∈ w
  contains : ∀ i v, v ∈ c.cell i → v ∈ w → v ∈ rs.flatten

theorem light_runs (ok : Good h c t w)
    (few : ((heavyVisits b c.heavy (tour I o s w)).length:ℝ) < mass I.p s / 8) :
    ∃ rs, Runs c o w (mass I.p s) rs := by
  let r := tour I o s w
  let l := lightTour I o s w b c.heavy
  have sub : l.Sublist r := List.filter_sublist
  obtain ⟨rs,flat,ord,cap⟩ := Tracks.ordered_runs b l
  obtain ⟨sel,sam⟩ := tour_inside I o s w
  obtain ⟨_,mn,_,cost,dec⟩ := ok.regular
  have nd : r.Nodup := (tour_perm I o s w).nodup_iff.mpr (h.distinct.sublist List.filter_sublist)
  refine ⟨rs,flat,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [flat]; exact (Route.shortcut I.D sub _ _).trans cost
  · rw [flat]; exact nd.sublist sub
  · intro x hx
    exact ⟨(ord x hx).1, (ord x hx).2.imp (fun {u v} => c.mono u v)⟩
  · have k := cap.trans (Nat.add_le_add_right (Tracks.shortcut_decreases b sub 0) 1)
    have bound : (rs.length:ℝ) ≤ L^6 := by
      have hu := Nat.cast_le (α:=ℝ) |>.mpr k
      rw [Nat.cast_add,Nat.cast_one] at hu
      have h₁ : 1 ≤ L^5 := one_le_pow₀ (by linarith [h.growth])
      have hh := mul_le_mul_of_nonneg_left (show 2 ≤ L by linarith [h.growth])
        (show 0 ≤ L^5 by linarith)
      unfold r at hu
      linarith only [hu,h₁,hh,dec]
    rw [h.log] at bound
    unfold labels logN
    exact_mod_cast bound
  · rw [flat]
    have eq : ((heavyVisits b c.heavy r).length:ℝ) + l.length = r.length := by
      exact_mod_cast (show (heavyVisits b c.heavy r).length + l.length = r.length from by
        rw [← List.length_append]
        exact (List.filter_append_perm (fun x => decide (b x ∈ c.heavy)) r).length_eq)
    change 3*mass I.p s/8 ≤ (l.length:ℝ)
    change (↑(heavyVisits b c.heavy r).length:ℝ) < _ at few
    change mass I.p s ≤ 2*(r.length:ℝ) at mn
    linarith only [mn,eq,few]
  · rw [flat]
    intro v hv
    obtain ⟨a,d⟩ := List.mem_filter.mp hv
    exact ⟨c.light (sel a) (by simpa using d),sam a⟩
  · rw [flat]
    intro i v hv hw
    have p := (c.mem_iff i v).mp hv
    exact List.mem_filter.mpr ⟨(tour_perm I o s w).mem_iff.mpr
      (List.mem_filter.mpr ⟨p.1,decide_eq_true hw⟩),by simp [p.2.1]⟩

end Gap.Target
