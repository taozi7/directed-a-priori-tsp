import Gap.ServeRegion
import Gap.Matrix
import Gap.ManyLarge
import Gap.Endpoints
import Gap.RegionCount

/-!
# One chronological batch from all regions

The index order is the order of the original reference walk, not the
order in which the strips are constructed. The proof checks the endpoint
walk, exclusive customer assignments, and the two bounds on their number.
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows Gap.Target.Input Gap.Segments
open scoped Classical
variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k t : ℝ}
  {g N B r : ℕ} {b : ℕ → ℕ} {c : Cells I s b N}
  {rs : List (List ℕ)} {X : GridData s r B}

private theorem put_together {K : Type} {u z : K → ℕ} {D : Directed ℕ ℝ}
    {η : ℝ} {jobs : K → List ℕ} (each : ∀ i, Plan D N η (u i) [] (z i) (jobs i))
    (ks : List K) (a b : ℕ) :
    Plan D N η a (ks.flatMap fun i => [u i,z i]) b (ks.flatMap jobs) := by
  induction ks generalizing a with
  | nil => exact .gap a b []
  | cons i ks ih =>
    exact .join (.gap a (u i) [])
      (.join (each i) (ih (z i)))

private theorem piece_count (f : Fin r × Fin B → List (Customer s)) :
    (((pieces r B).flatMap f).length:ℝ) = ∑ a, ∑ i, ((f (i,a)).length:ℝ) := by
  have lengths {m : ℕ} (w : Fin m → List (Customer s)) :
      ((List.finRange m).flatMap w).length = ∑ i, (w i).length := by
    rw [List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange _),
      List.toFinset_finRange]
  simp only [pieces,List.flatMap_assoc,List.flatMap_map,lengths]
  push_cast
  exact Finset.sum_comm

theorem combine (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t) (ok : Good h c t w)
    (runs : Runs c o w (mass I.p s) rs) (board : Board c w rs X)
    (no : ¬WindowEvent I o s t (diameter L g) w) :
    Restored I o s k g := by
  have pos : 0 < mass I.p s := lt_of_lt_of_le (by norm_num) (regular_scale h hl).1
  obtain ⟨f,price,embed⟩ := board_endpoints board runs pos
  let d := fun a => Classical.choice
    (serve_region h hl sc ok runs board a (fun i => f i a) (embed a))
  let work := fun p : Fin r × Fin B => (d p.2).jobs p.1
  let batch := (pieces r B).flatMap work
  have assigned : Realize.Assigned (fun _ => True) work := by
    refine ⟨fun _ _ _ => trivial,fun p => (d p.2).owned.nodup p.1,?_⟩
    rintro ⟨i,a⟩ ⟨j,b'⟩ v hx hy
    have eq : a = b' := pool_disjoint ((d a).owned.inside i v hx)
      ((d b').owned.inside j v hy)
    subst b'
    exact Prod.ext ((d a).owned.unique i j v hx hy) rfl
  have nd : batch.Nodup := assigned.flatten (pieces_nd _ _)
  let u := fun p : Fin r × Fin B => leftEnd N X p.1 p.2 (f p.1 p.2)
  let z := fun p : Fin r × Fin B => rightEnd N X p.1 p.2 (f p.1 p.2)
  have plans : ∀ p, Plan I.D N ((N:ℝ)^2*t) (u p) [] (z p) ((work p).map Subtype.val) :=
    fun p => (d p.2).plan p.1
  have plan : Plan I.D N ((N:ℝ)^2*t) o
      ((pieces r B).flatMap fun p => [u p,z p]) o (batch.map Subtype.val) := by
    unfold batch
    rw [List.map_flatMap]
    exact put_together (u:=u) (z:=z) plans (pieces r B) o o
  let y := fun a => ∑ i, (((d a).jobs i).length:ℝ)
  let big := fun a => largeVisits N X a (d a).mark
  let lost := fun a => if Short I N t X a then 0 else (nVisits N X a:ℝ)
  have large : ∑ a, big a ≤ mass I.p s / 12 :=
    few_large h sc ok runs board no (fun a => (d a).mark) (fun a => (d a).back)
  obtain ⟨lo,hi⟩ := region_count h hl sc board.bound
    (fun a => (nVisits N X a:ℝ)) big (fun a => (d a).n) y lost
    (fun a => (d a).count) (fun a => (d a).cap) (fun a => (d a).reward)
    (visit_total board runs) (long_loss board runs sc.pos) large
  have len : ((batch.map Subtype.val).length:ℝ) = ∑ a, y a := by
    rw [List.length_map]
    exact piece_count work
  refine ⟨N,(N:ℝ)^2*t,_,_,plan,mul_nonneg (sq_nonneg _) sc.pos.le,
    le_trans (by decide) sc.large,price,?_,nd.map Subtype.val_injective,
    lo.trans_eq len.symm,len.trans_le hi,sc.price⟩
  intro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  exact List.mem_toFinset.mp x.property

/-- The entire deterministic light-customer construction, including all
cell and network choices. Only hypotheses about the given reference
sample enter this theorem. -/
theorem light_construction (h : Input I o s T L k g) (hl : 819200 ≤ L)
    (sc : CutScale I.vertices.length L (mass I.p s) k g N t) (ok : Good h c t w)
    (runs : Runs c o w (mass I.p s) rs)
    (no : ¬WindowEvent I o s t (diameter L g) w) :
    Restored I o s k g := by
  obtain ⟨r,B,X,board⟩ := matrix h hl sc ok runs
  exact combine h hl sc ok runs board no

end Gap.Target
