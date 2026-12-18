import Gap.Supremum

/-!
# Relabeling a finite support

An instance has a finite support listed without duplicates. Its ambient
vertex type need not be finite. A customer is assigned its position in
the support list. The decoder extends to unused natural numbers by
returning the first customer. Such labels never occur in an order or
in a realization of the product law.
-/

noncomputable section
namespace Gap.Relabel
open Gap.Model Gap.Supremum

variable {V W : Type}

/-- Pull back the directed metric along a map defined on all labels. -/
def pullback (D : Directed V ℝ) (d : W → V) : Directed W ℝ where
  d x y := D.d (d x) (d y)
  self x := D.self (d x)
  pos x y := D.pos (d x) (d y)
  tri x y z := D.tri (d x) (d y) (d z)

theorem cycle_pullback (D : Directed V ℝ) (d : W → V) (l : List W) :
    cycle (pullback D d) l = cycle D (l.map d) := by
  have aux (xs : List W) (x y : W) :
      walk (pullback D d) x xs y = walk D (d x) (xs.map d) (d y) := by
    induction xs generalizing x with
    | nil => rfl
    | cons z zs ih => rw [walk,List.map_cons,walk,ih]; rfl
  cases l with
  | nil => rfl
  | cons x xs => exact aux xs x x

theorem map_cancel (e : V → W) (d : W → V) (l : List V)
    (he : ∀ x ∈ l, d (e x) = x) : (l.map e).map d = l := by
  rw [List.map_map]
  exact (List.map_congr_left (g := id) (fun x hx => he x hx)).trans (List.map_id l)

/-- Equality of the cost for each order suffices for equality of the
optima. The chosen minimizing permutations may differ on tied costs. -/
theorem min_map (e : V → W) (d : W → V) (l : List V)
    (he : ∀ x ∈ l, d (e x) = x) (f : List V → ℝ) (g : List W → ℝ)
    (hc : ∀ t, t.Perm l → g (t.map e) = f t) :
    minCost (l.map e) g = minCost l f := by
  apply le_antisymm
  · exact (min_le _ _ _ ((best_perm l f).map e)).trans_eq (hc _ (best_perm l f))
  let t := best (l.map e) g
  have hp : t.Perm (l.map e) := best_perm _ _
  have hm : (t.map d).Perm l := by
    have h := hp.map d
    rwa [map_cancel e d l he] at h
  have hr : (t.map d).map e = t := by
    apply map_cancel
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (hp.subset hx)
    rw [he _ hy]
  apply (min_le _ _ _ hm).trans_eq
  rw [← hc _ hm,hr]
  rfl

/-- Bernoulli sampling commutes with a probability-preserving map. -/
theorem mean_map (e : V → W) (p : V → ℝ) (q : W → ℝ) (l : List V)
    (he : ∀ x ∈ l, q (e x) = p x) (g : List W → ℝ) :
    mean q (l.map e) g = mean p l (fun s => g (s.map e)) := by
  induction l generalizing g with
  | nil => rfl
  | cons x xs ih =>
    have ht : ∀ z ∈ xs, q (e z) = p z := fun z hz => he z (List.mem_cons_of_mem _ hz)
    rw [List.map_cons,mean,mean,he x (by simp),ih ht g,ih ht (fun s => g (e x::s))]
    rfl

variable [DecidableEq V] [DecidableEq W]

theorem sample_map (e : V → W) (d : W → V) (l s : List V)
    (hl : ∀ x ∈ l, d (e x) = x) (hs : ∀ x ∈ s, d (e x) = x) :
    onSample (s.map e) (l.map e) = (onSample s l).map e := by
  unfold onSample
  rw [List.filter_map]
  apply congrArg (List.map e)
  apply List.filter_congr
  intro x hx
  apply decide_eq_decide.mpr
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    have h' : y = x := (hs _ hy).symm.trans ((congrArg d he).trans (hl _ hx))
    exact h' ▸ hy
  exact fun h => List.mem_map_of_mem h

/-- General transfer of the optimizations along a support embedding.
All arc lengths are evaluated in the pulled-back directed metric. -/
theorem transfer (I : Instance V) (J : Instance W) (e : V → W) (d : W → V)
    (hinv : ∀ x ∈ I.vertices, d (e x) = x)
    (hv : J.vertices = I.vertices.map e) (hd : J.D = pullback I.D d)
    (hq : ∀ x ∈ I.vertices, J.p (e x) = I.p x) :
    P J = P I ∧ B J = B I ∧
    ∀ r, (∀ x ∈ J.vertices, J.p x = r) ↔ (∀ x ∈ I.vertices, I.p x = r) := by
  have hs : ∀ l : List V, l ⊆ I.vertices → ∀ x ∈ l, d (e x) = x :=
    fun _ h x hx => hinv x (h hx)
  have hcy (l : List V) (hl : l ⊆ I.vertices) : cycle J.D (l.map e) = cycle I.D l := by
    rw [hd,cycle_pullback,map_cancel _ _ _ (hs l hl)]
  refine ⟨?_,?_,?_⟩
  · unfold P
    rw [hv]
    apply min_map e d _ hinv
    intro l hl
    unfold expected
    rw [hv,mean_map e I.p J.p _ hq]
    apply mean_congr
    intro w hw
    rw [sample_map _ d _ _ (hs l hl.subset) (hs w hw.subset)]
    exact hcy _ (List.filter_sublist.subset.trans hl.subset)
  · unfold B
    rw [hv,mean_map e I.p J.p _ hq]
    apply mean_congr
    intro w hw
    unfold post
    rw [hv,sample_map _ d _ _ hinv (hs w hw.subset)]
    have sub : onSample w I.vertices ⊆ I.vertices := List.filter_sublist.subset
    apply min_map e d _ (hs _ sub)
    exact fun l hl => hcy _ (hl.subset.trans sub)
  · intro r
    rw [hv]
    constructor
    · intro h x hx
      exact (hq x hx).symm.trans (h _ (List.mem_map_of_mem hx))
    · intro h y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact (hq x hx).trans (h _ hx)

/-- The natural labels preserve size, both optima, and every choice
of a common activation probability. -/
theorem relabel (I : Instance V) (hn : 0 < I.vertices.length) :
    ∃ J : Instance ℕ, J.vertices.length = I.vertices.length ∧ P J = P I ∧ B J = B I ∧
      ∀ r, (∀ x ∈ J.vertices, J.p x = r) ↔ (∀ x ∈ I.vertices, I.p x = r) := by
  let e := fun x => I.vertices.idxOf x
  let d := fun i : ℕ => I.vertices[i]?.getD (I.vertices.head (List.ne_nil_of_length_pos hn))
  have hinv : ∀ x ∈ I.vertices, d (e x) = x := by
    intro x hx
    simp [d,e,List.getElem?_idxOf hx]
  let J : Instance ℕ := {
    D := pullback I.D d
    vertices := I.vertices.map e
    nodup := I.nodup.map_on (fun x hx y hy he =>
      (hinv x hx).symm.trans ((congrArg d he).trans (hinv y hy)))
    p := I.p ∘ d
    pos := fun _ => I.pos _
    le := fun _ => I.le _ }
  exact ⟨J,List.length_map e,transfer I J e d hinv rfl rfl
    (fun x hx => congrArg I.p (hinv x hx))⟩

theorem support_pos (I : Instance V) (hb : 0 < B I) : 0 < I.vertices.length := by
  obtain ⟨_,hp,hu⟩ := sandwich I
  by_contra! h
  have he := Nat.eq_zero_of_le_zero h
  rw [he,Nat.cast_zero,zero_mul] at hu
  exact (not_lt.mpr (hp.trans hu)) hb

theorem ratio_mem (I : Instance V) (hb : 0 < B I) :
    P I / B I ∈ ratios I.vertices.length := by
  obtain ⟨J,hn,hp,he,_⟩ := relabel I (support_pos I hb)
  exact ⟨J,hn,he.symm ▸ hb,by rw [hp,he]⟩

theorem equal_ratio_mem (I : Instance V) (hb : 0 < B I)
    (hc : ∃ r, ∀ x ∈ I.vertices, I.p x = r) :
    P I / B I ∈ equalRatios I.vertices.length := by
  obtain ⟨J,hn,hp,he,hu⟩ := relabel I (support_pos I hb)
  obtain ⟨r,hr⟩ := hc
  exact ⟨J,hn,⟨r,(hu r).mpr hr⟩,he.symm ▸ hb,by rw [hp,he]⟩

theorem le_gap (I : Instance V) (hb : 0 < B I) :
    P I / B I ≤ gap I.vertices.length :=
  le_csSup (bounded _) (ratio_mem I hb)

theorem le_equal_gap (I : Instance V) (hb : 0 < B I)
    (hc : ∃ r, ∀ x ∈ I.vertices, I.p x = r) :
    P I / B I ≤ equalGap I.vertices.length :=
  le_csSup (equal_bounded _) (equal_ratio_mem I hb hc)

/-- Replacing natural labels by arbitrary ambient types does not change
the admissible ratios. The support itself remains a finite list. -/
theorem ratios_all (n : ℕ) : ratios n =
    {x | ∃ (U : Type) (inst : DecidableEq U) (I : Instance U),
      I.vertices.length = n ∧ 0 < @B U inst I ∧ x = @P U inst I / @B U inst I} := by
  ext x
  constructor
  · rintro ⟨I,h⟩
    exact ⟨ℕ,inferInstance,I,h⟩
  · rintro ⟨U,inst,I,rfl,hb,rfl⟩
    exact ratio_mem I hb

theorem equal_ratios_all (n : ℕ) : equalRatios n =
    {x | ∃ (U : Type) (inst : DecidableEq U) (I : Instance U),
      I.vertices.length = n ∧ (∃ r, ∀ v ∈ I.vertices, I.p v = r) ∧
      0 < @B U inst I ∧ x = @P U inst I / @B U inst I} := by
  ext x
  constructor
  · rintro ⟨I,h⟩
    exact ⟨ℕ,inferInstance,I,h⟩
  · rintro ⟨U,inst,I,rfl,hc,hb,rfl⟩
    exact equal_ratio_mem I hb hc

/-- One size threshold and one constant work simultaneously for every
ambient vertex type. Even when B vanishes the undivided estimate holds. -/
theorem upper_all (h : TightGaps) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (U : Type) [DecidableEq U] (I : Instance U), n₀ ≤ I.vertices.length →
        (Nat.log 2 I.vertices.length:ℝ) * P I ^ 3 ≤ C * I.vertices.length * B I ^ 3 := by
  obtain ⟨C,hC,n₀,hn,hu⟩ := (tight_iff.mp h).1
  refine ⟨C,hC,n₀,hn,?_⟩
  intro U inst I hi
  obtain ⟨hb,hp,hbnd⟩ := sandwich I
  rcases hb.eq_or_lt with hz | hpos
  · have he : P I = 0 := le_antisymm (by simpa [← hz] using hbnd) (hb.trans hp)
    simp [he,← hz]
  obtain ⟨J,hlen,hP,hB,_⟩ := relabel I (by omega)
  simpa only [hlen,hP,hB] using hu J (by omega) (by rw [hB]; exact hpos)

end Gap.Relabel
end
