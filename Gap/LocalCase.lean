import Gap.Action
import Gap.WholeLayer

/-!
# The local alternative in a stable cell

A nonordinary cell has a long path with fixed exits. In an ordinary cell
we select one representative per small equivalence class. The sum of the
integral flow values either supplies an active layer or makes this record
subject to the simultaneous occupancy estimate.
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Target.Input Gap.RankGeometry
open scoped Classical

variable {r N g j : ℕ} {t : ℝ}

namespace LocalCase

/-- Choose the first eligible label in each represented equivalence class. -/
theorem representatives (R : Fin r → Fin r → Prop) (e : Equivalence R)
    (P : Fin r → Prop) :
    ∃ S : Finset (Fin r),
      (∀ i ∈ S, ∀ k ∈ S, i ≠ k → ¬R i k) ∧ (∀ i ∈ S, P i) ∧
      ∀ i, P i → ∃ k ∈ S, R k i := by
  let S := Finset.univ.filter (fun i => P i ∧ ∀ k, P k → R k i → i ≤ k)
  have mem (i : Fin r) : i ∈ S ↔ P i ∧ ∀ k, P k → R k i → i ≤ k := by simp [S]
  refine ⟨S, ?_, fun i hi => ((mem i).mp hi).1, ?_⟩
  · intro i hi k hk ne h
    obtain ⟨pi,mi⟩ := (mem i).mp hi
    obtain ⟨pk,mk⟩ := (mem k).mp hk
    exact ne (le_antisymm (mi k pk (e.symm h)) (mk i pi h))
  · intro i pi
    let U := Finset.univ.filter (fun k => P k ∧ R k i)
    have hn : U.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pi, e.refl _⟩⟩
    obtain ⟨pk,hk⟩ := (Finset.mem_filter.mp (U.min'_mem hn)).2
    refine ⟨U.min' hn, (mem _).mpr ⟨pk, ?_⟩, hk⟩
    intro a pa he
    exact U.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pa, e.trans he hk⟩)

variable {V : Type} {D : Directed V ℝ} {X : Fin r → ℕ → List V}
  {H : ℕ → V → Prop} {filler : Fin r → V}

theorem nodup_selection (f : Fin r → List V) (nd : ((List.finRange r).flatMap f).Nodup)
    (U : Finset (Fin r)) : (U.toList.flatMap f).Nodup := by
  obtain ⟨l,hp,hs⟩ := List.subperm_iff.mp (U.nodup_toList.subperm
    (show U.toList ⊆ List.finRange r from fun _ _ => List.mem_finRange _))
  have a : (l.flatMap f).Perm ((List.finRange r).flatMap f) :=
    hp.flatMap (fun _ _ => .refl _)
  exact (a.nodup_iff.mpr nd).sublist (hs.flatMap f)

theorem length_selection (f : Fin r → List V) (U : Finset (Fin r)) :
    (U.toList.flatMap f).length = ∑ i ∈ U, (f i).length := by
  rw [List.length_flatMap, ← List.sum_toFinset _ U.nodup_toList, Finset.toList_toFinset]

/-- A long cell uses a single full excursion, so its transition is the
identity even on large classes. -/
theorem long_layer (A : TrackRegion D t N g X H filler)
    (R : ℝ) (hj : j < N) (long : ¬ (A.cells j).ordinary) : ActiveLayer A R j := by
  obtain ⟨i,l,hl,nd,inside,price⟩ := A.long j hj long
  let jobs (k : Fin r) := if k = i then l else []
  let a : Reset.Step (Fin r) :=
    ⟨Equiv.refl _, fun k => (jobs k).length, fun _ => Nat.cast_nonneg _⟩
  have only (k : Fin r) (v : V) (hv : v ∈ jobs k) : k = i ∧ v ∈ l := by
    by_cases he : k = i
    · exact ⟨he, by simpa [jobs, he] using hv⟩
    · simp [jobs, he] at hv
  have assigned : Realize.Assigned (H j) jobs := by
    refine ⟨fun k v hv => inside _ (only k v hv).2, ?_, ?_⟩
    · intro k
      by_cases hk : k = i <;> simp [jobs, hk, nd]
    · exact fun x y v hx hy => (only x v hx).1.trans (only y v hy).1.symm
  have hn := A.reg.pos.trans A.reg.scale
  have stay (k : Fin r) :
      Segments.Cheap D ((N:ℝ)^2*t) (A.Z j k) ⟨A.Z (j+1) k, []⟩ := by
    apply Segments.short_walk hn
    change D.d (A.Z j k) (A.Z (j+1) k) ≤ _
    linarith only [A.reg.step_cost hj (Tracks.steps_id A.cells j k), A.reg.scale, hn]
  refine ⟨a, jobs, ⟨assigned, fun _ => rfl, stay, ?_⟩, ?_,
    fun k => (Tracks.Same.equivalence _ _ _).refl k, fun _ _ => rfl⟩
  · intro k
    change Segments.Cheap D _ _ ⟨A.Z (j+1) k, jobs k⟩
    by_cases hk : k = i
    · subst k
      rw [show jobs i = l from if_pos rfl]
      exact Segments.short_walk hn _ price
    · rw [show jobs k = [] from if_neg hk]
      exact stay k
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [a, jobs, hl]
    · intro k _ hk
      simp [a, jobs, hk]

end LocalCase

variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k : ℝ} {b : ℕ → ℕ}
  {c : Cells I s b N} {X : Fin r → ℕ → List (Customer s)}
  {H : ℕ → Customer s → Prop} {filler : Fin r → Customer s}

namespace LocalCase

/-- The rank-family representation of an ordinary stable cell. -/
def family (A : TrackRegion (subD I s) t N g X H filler) (hr : 1 ≤ r)
    (stable : Tracks.Stable (Tracks.steps A.cells) N j)
    (ord : (A.cells j).ordinary) : Family (Fin r) (Customer s) :=
  ⟨A.cells, N, j, ⟨0, hr⟩, stable, ord⟩

/-- All small-class visits in this cell are counted by the very same
record to which the unconditional occupancy bound applies. -/
theorem poor_count (h : Input I o s T L k g) (ok : Good h c t w)
    (hr : 1 ≤ r) (lim : r ≤ labels I)
    (A : TrackRegion (subD I s) t N g X H filler) (hj : j < N)
    (stable : Tracks.Stable (Tracks.steps A.cells) N j) (ord : (A.cells j).ordinary)
    (u : Fin I.vertices.length) (cell : ∀ v, H j v ↔ v.val ∈ c.cell u.val)
    (cover : ∀ v, (∃ i, v ∈ X i j) ↔ H j v ∧ v.val ∈ w)
    (nd : ((List.finRange r).flatMap fun i => X i j).Nodup)
    (S : Finset (Fin r)) (distinct : ∀ i ∈ S, ∀ l ∈ S, i ≠ l → ¬cls A j i l)
    (small : ∀ i ∈ S, ¬Large A (diameter L g) j i)
    (full : ∀ i, ¬Large A (diameter L g) j i → ∃ l ∈ S, cls A j l i)
    (poor : (∑ i ∈ S, ((family A hr stable ord).rebase i).value) < 10*N*(g:ℝ)) :
    (∑ i, (X i j).length) ≤ N/100 + largeCount A (diameter L g) j := by
  let D : Encoding.Record (Customer s) I.vertices.length (labels I) :=
    ⟨u, ⟨r, Nat.lt_succ_of_le lim⟩, family A hr stable ord, S⟩
  let visits := fun i => X i j
  let U := Finset.univ.filter (fun i => ∃ l ∈ S, cls A j l i)
  have actual : Encoding.Actual I s N L g
      (Encoding.batchCatalogue I s h.clients (members c)) t D :=
    ⟨⟨fun v => (A.member j hj v).trans (cell v), A.short j hj⟩, distinct,
      fun i hi => le_of_not_gt (small i hi), poor⟩
  have hv : Encoding.Visits I s t D w visits := by
    refine ⟨?_, fun i _ => A.route j hj i, ?_, nodup_selection visits nd U⟩
    · intro i v hv
      obtain ⟨hm, hw⟩ := (cover v).mp ⟨i,hv⟩
      have hi : X i j ≠ [] := List.ne_nil_of_mem hv
      exact ⟨(A.visits j hj i).mpr hi, (A.member j hj v).mpr hm, hw⟩
    · exact fun v hm hw => (cover v).mpr ⟨(A.member j hj v).mp hm, hw⟩
  have bound : (∑ i ∈ U, (X i j).length) ≤ N/100 := by
    rw [← length_selection visits U]
    exact ok.occupancy actual hv
  refine le_trans ?_ (Nat.add_le_add_right bound _)
  unfold largeCount U
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : Large A (diameter L g) j i
  · rw [if_pos hi]; exact Nat.le_add_left _ _
  · rw [if_neg hi, if_pos (full i hi), Nat.add_zero]

end LocalCase
/-- For every stable cell, either assign exactly 10Ng jobs in a feasible
layer that preserves classes and fixes large labels, or charge all except
at most N/100 visits to large classes. Cell indices beyond the catalogue
are necessarily empty. -/
theorem local_case (h : Input I o s T L k g) (ok : Good h c t w)
    (hr : 1 ≤ r) (lim : r ≤ labels I)
    (A : TrackRegion (subD I s) t N g X H filler) (j : ℕ) (hj : j < N)
    (stable : Tracks.Stable (Tracks.steps A.cells) N j)
    (u : ℕ) (cell : ∀ v, H j v ↔ v.val ∈ c.cell u)
    (cover : ∀ v, (∃ i, v ∈ X i j) ↔ H j v ∧ v.val ∈ w)
    (nd : ((List.finRange r).flatMap fun i => X i j).Nodup) :
    ActiveLayer A (diameter L g) j ∨
      (∑ i, (X i j).length) ≤ N/100 + largeCount A (diameter L g) j := by
  by_cases ord : (A.cells j).ordinary
  case neg => exact .inl (LocalCase.long_layer A _ hj ord)
  by_cases hu : u < I.vertices.length
  case neg =>
    right
    have hempty (i : Fin r) : X i j = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hv
      have hm := (cell v).mp ((cover v).mp ⟨i,hv⟩).1
      exact hu (c.bounded u ((c.used_iff u).mpr ⟨v.val,hm⟩))
    simp [hempty]
  obtain ⟨S,distinct,small,full⟩ := LocalCase.representatives (cls A j)
    (Tracks.Same.equivalence _ _ _) (fun i => ¬Large A (diameter L g) j i)
  let F := LocalCase.family A hr stable ord
  by_cases poor : (∑ i ∈ S, (F.rebase i).value) < 10*N*(g:ℝ)
  · exact .inr (LocalCase.poor_count h ok hr lim A hj stable ord ⟨u,hu⟩
      cell cover nd S distinct small full poor)
  left
  have hn : ((10*N*g:ℕ):ℝ) ≤ ∑ i ∈ S, (F.rebase i).value := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact le_of_not_gt poor
  obtain ⟨a,jobs,layer,weight,same,fixed⟩ := WholeLayer.layer F (subD I s) A.Z
    (D₀ := diameter L g) A.reg hj S distinct (fun i hi => le_of_not_gt (small i hi))
    (10*N*g) hn
  have he : F.c.member = H j := funext (fun v => propext (A.member j hj v))
  rw [he] at layer
  exact ⟨a,jobs,layer,by simpa using weight,same,fixed⟩

end Gap.Target
