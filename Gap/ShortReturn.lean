import Gap.Reference

/-!
# From disjoint pieces of the reference tour to packed windows

This connects the list segmentation used for tracks to the ordered
endpoint pairs required by the simultaneous sampling argument.
-/
noncomputable section
namespace Gap.Target
open Gap.Model Gap.Windows

private theorem route_eq (I : Instance ℕ) (a z : ℕ) (xs : List ℕ) :
    Tracks.route I.D.d a xs z = walk I.D a xs z := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [Tracks.route, walk, ih]

private theorem inside_eq (I : Instance ℕ) (a z : ℕ) (xs : List ℕ) :
    Tracks.inside I.D.d (a :: (xs ++ [z])) = walk I.D a xs z := by
  induction xs generalizing a with
  | nil => change I.D.d a z + 0 = I.D.d a z; rw [add_zero]
  | cons x xs ih =>
    change I.D.d a x + Tracks.inside I.D.d (x :: (xs ++ [z])) = _
    rw [ih, walk]

private theorem endpoints {l : List ℕ} (hl : l.length = 100) :
    ∃ (i : ℕ × ℕ) (mid : List ℕ), l = i.1 :: (mid ++ [i.2]) := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    have hn : xs ≠ [] := by intro he; simp [he] at hl
    exact ⟨(x, xs.getLast hn), xs.dropLast, by simp [List.dropLast_append_getLast hn]⟩

/-- A single function of each endpoint pair specifies its interior.
No ambiguity is possible since the whole list of points is duplicate-free. -/
private theorem unpack (I : Instance ℕ) {t D : ℝ} (ws : List (List ℕ))
    (hd : ws.flatten.Nodup)
    (ok : ∀ v ∈ ws, v.length = 100 ∧ Tracks.inside I.D.d v ≤ t ∧
      ∀ a ∈ v, ∀ z ∈ v, I.D.d z a ≤ 2*D) :
    ∃ (wins : List (ℕ × ℕ)) (f : ℕ × ℕ → List ℕ),
      wins.flatMap (points f) = ws.flatten ∧ wins.length = ws.length ∧
      ∀ i ∈ wins, (points f i).length = 100 ∧ span I f i ≤ t ∧ I.D.d i.2 i.1 ≤ 2*D := by
  induction ws with
  | nil => exact ⟨[],fun _ => [],rfl,rfl,by simp⟩
  | cons v ws ih =>
    rw [List.flatten_cons,List.nodup_append] at hd
    obtain ⟨h₁,h₂,h₃⟩ := ok v (by simp)
    obtain ⟨i,u,hv⟩ := endpoints h₁
    obtain ⟨wins,f,eq,len,good⟩ := ih hd.2.1 (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    let f' := fun j => if j = i then u else f j
    have notin : i ∉ wins := by
      intro hi
      have h : i.1 ∈ ws.flatten := by
        rw [← eq]; exact List.mem_flatMap.mpr ⟨i,hi,by simp [points]⟩
      exact List.disjoint_left.mp hd.2.2 (by rw [hv]; simp : i.1 ∈ v) h
    have change₁ : points f' i = v := by simp [hv,points,f']
    have other : ∀ j ∈ wins, f' j = f j :=
      fun j hj => if_neg (show j ≠ i from fun e => notin (e ▸ hj))
    have other' : ∀ j ∈ wins, points f' j = points f j := by
      intro j hj; simp only [points,other j hj]
    refine ⟨i :: wins,f',?_,by simp [len],?_⟩
    · rw [List.flatMap_cons,change₁,List.flatMap_congr other',eq,List.flatten_cons]
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [change₁]
      refine ⟨h₁,?_,h₃ _ (by rw [hv]; simp) _ (by rw [hv]; simp)⟩
      rw [hv,inside_eq] at h₂
      simpa only [span,f',if_true] using h₂
    · simpa only [other' j hj, span, other j hj] using good j hj

variable {I : Instance ℕ} {o : ℕ} {s w : List ℕ} {T L k t : ℝ} {g : ℕ} {b : ℕ → ℕ}

/-- Enough visits to short-return pieces imply the actual window event. -/
theorem event_of_segments (h : Input I o s T L k g) (reg : Regular I o s L b w)
    (pos : 0 < t) {seg : List (List ℕ)}
    (sub : seg.flatten.Sublist (tour I o s w))
    (many : mass I.p s / 12 ≤ seg.flatten.length)
    (loss : 99 * (seg.length:ℝ) + 100 * (4/t) ≤ mass I.p s / 20)
    (back : ∀ v ∈ seg, ∀ x ∈ v, ∀ y ∈ v, I.D.d y x ≤ 2*diameter L g) :
    WindowEvent I o s t (diameter L g) w := by
  have md : Tracks.Metric I.D.d := ⟨I.D.self,I.D.pos,I.D.tri⟩
  have price := reg.2.2.2.1
  have budget := (route_eq I o o _).le.trans price
  obtain ⟨ws,sub',short,len⟩ := Tracks.short_windows md o budget sub pos many loss
  have nd := (tour_perm I o s w).nodup_iff.mpr (h.distinct.sublist List.filter_sublist)
  have eq : ∀ v ∈ ws, v.length = 100 ∧ Tracks.inside I.D.d v ≤ t ∧
      ∀ a ∈ v, ∀ z ∈ v, I.D.d z a ≤ 2 * diameter L g := by
    intro v hv
    obtain ⟨e,c,u,hu,hsub⟩ := short v hv
    exact ⟨e,c,fun a ha z hz => back u hu a (hsub.sublist.subset ha) z (hsub.sublist.subset hz)⟩
  obtain ⟨wins,f,he,hc,hf⟩ := unpack I ws (nd.sublist sub') eq
  obtain ⟨hs,hw⟩ := tour_inside I o s w
  refine ⟨wins,f,pack_of_tour nd hs hw (fun i hi => (hf i hi).1) price (by rw [he]; exact sub'),
    ?_,fun i hi => (hf i hi).2.1,fun i hi => (hf i hi).2.2⟩
  rw [hc]
  linarith only [len]

end Gap.Target
