import Gap.Budget
import Gap.Peel

/-!
# Exhausting one dyadic band by local batches

The only ordering hypothesis is a successful batch on each eligible residual
sublist. Each batch can rearrange its clients arbitrarily. The construction
records calls in the order used by Budget.join. Its residual is a sublist of
the input, and concatenation with that residual is a permutation of the input.
-/
noncomputable section
namespace Gap.Dyadic
open Model Budget Windows

variable {V : Type} [DecidableEq V]
  {I : Instance V} {o : V} {A β T L : ℝ} {j h H : ℕ} {s : List V}

def top (T L : ℝ) (j h : ℕ) : ℝ := T^2 * L / (2^j * 2^h)
def cutoff (T L : ℝ) : ℝ := T^2 / L^8
def scale (T L : ℝ) (j : ℕ) : ℝ := (T * 2^j)^2 * L

theorem next_top (T L : ℝ) (j h : ℕ) :
    top T L j (h+1) = top T L j h / 2 := by
  unfold top
  rw [pow_succ (2:ℝ) h, div_div, mul_assoc ((2:ℝ)^j)]

/-- One local batch for the rounded choice of g. A plays the role of 2/c.
The two power comparisons specify the required rounding accuracy. -/
def Available (I : Instance V) (o : V) (A β T L : ℝ) (j : ℕ) (l : List V) : Prop :=
  let M := mass I.p l
  let t := scale T L j
  ∃ (clients : List V) (g u : ℝ),
    clients ⊆ l ∧ clients.Nodup ∧ 0 < g ∧
    t^2 ≤ M^2*g^5 ∧ M^2*g^5 ≤ 32*t^2 ∧ u^2 ≤ 4*g ∧
    2*M*g ≤ A*clients.length ∧
    depotCost I o clients * t ≤ β*(t + M*g^2*u)

/-- Only the lower endpoint of the band's probability range is used for
progress. Its upper endpoint can be used to prove the initial mass bound. -/
structure Band (I : Instance V) (o : V) (A β T L : ℝ) (j : ℕ) (s : List V) : Prop where
  ha : 0 ≤ A
  hb : 0 ≤ β
  ht : 0 < T
  hl : 0 < L
  nd : s.Nodup
  initial : mass I.p s ≤ top T L j 0
  prob : ∀ v ∈ s, 1 / (2 * (T * 2^j)) ≤ I.p v
  batch : ∀ l : List V, l.Sublist s → cutoff T L ≤ mass I.p l →
    Available I o A β T L j l

theorem Band.top_pos (b : Band I o A β T L j s) (h : ℕ) : 0 < top T L j h := by
  have := b.ht
  have := b.hl
  unfold top
  positivity

theorem Band.cut_pos (b : Band I o A β T L j s) : 0 < cutoff T L := by
  have := b.ht
  have := b.hl
  unfold cutoff
  positivity

/-- The dyadic upper endpoint and the lower rounding inequality supply
the growth estimate needed by Budget.decay. -/
theorem growth {M g : ℝ} (pos : 0 < M) (cap : M ≤ top T L j h)
    (lower : (scale T L j)^2 ≤ M^2*g^5) : (2:ℝ)^(6*j+2*h) ≤ g^5 := by
  have e := (le_div_iff₀ (by positivity : (0:ℝ) < 2^j * 2^h)).mp cap
  have p : M * (((2:ℝ)^j)^3 * 2^h) ≤ scale T L j := by
    unfold scale
    linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg ((2:ℝ)^j))]
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  calc
    M^2 * (2:ℝ)^(6*j+2*h) = (M * (((2:ℝ)^j)^3 * 2^h))^2 := by
      rw [show 6*j+2*h = j*6+h*2 by omega, pow_add, pow_mul (2:ℝ) j, pow_mul (2:ℝ) h]
      ring
    _ ≤ scale T L j ^ 2 := pow_le_pow_left₀ (by positivity) p _
    _ ≤ _ := lower

omit [DecidableEq V] in
theorem size_le_mass {k : ℝ} (hk : 0 < k) (l : List V)
    (p : ∀ i ∈ l, 1/(2*k) ≤ I.p i) :
    (l.length : ℝ) ≤ 2*k*mass I.p l := by
  induction l with
  | nil => simp [mass]
  | cons x xs ih =>
    have h := (div_le_iff₀ (by positivity : 0 < 2*k)).mp (p x (by simp))
    have rest := ih (fun i hi => p i (List.mem_cons_of_mem _ hi))
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, mass]
    linarith

/-- Consume one local batch. In particular termination follows from its
size bound, independently of how its service list was ordered. -/
theorem take_one (b : Band I o A β T L j s) {l : List V} (sub : l.Sublist s)
    (big : cutoff T L ≤ mass I.p l) (cap : mass I.p l ≤ top T L j h)
    (above : top T L j (h+1) < mass I.p l) :
    ∃ (z : Call V) (rest : List V),
      Good I o A β T (top T L j h) j h z ∧
      z.M = mass I.p l ∧ z.removed = mass I.p z.clients ∧
      rest.Sublist l ∧ rest.length < l.length ∧ (z.clients ++ rest).Perm l ∧
      mass I.p l = z.removed + mass I.p rest := by
  obtain ⟨clients, g, u, inc, nd, hg, lower, rounded, log, count, price⟩ := b.batch l sub big
  have pos := b.cut_pos.trans_le big
  have ne : clients ≠ [] := by
    intro e
    have p : 0 < 2 * mass I.p l * g := by positivity
    rw [e, List.length_nil, Nat.cast_zero, mul_zero] at count
    exact (not_lt.mpr count) p
  obtain ⟨rest, ss, perm, mass_eq⟩ := peel I.p (sub.nodup b.nd) nd inc
  have shrink : rest.length < l.length := by
    have eq := perm.length_eq
    rw [List.length_append] at eq
    have len := List.length_pos_iff.mpr ne
    omega
  refine ⟨⟨clients, mass I.p l, g, mass I.p clients, scale T L j, u⟩, rest,
    ?_, rfl, rfl, ss, shrink, perm, mass_eq⟩
  have ht := b.ht
  have hl := b.hl
  refine ⟨?_, hg.le, growth pos cap lower, ?_, rounded, log, ?_, price⟩
  · rw [next_top] at above
    change top T L j h ≤ 2 * mass I.p l
    linarith only [above]
  · change 0 < scale T L j
    unfold scale
    positivity
  · have sz := size_le_mass (I := I) (by positivity : 0 < T * 2^j) clients
      (fun i hi => b.prob i (sub.subset (inc hi)))
    change mass I.p l * g ≤ A * T * 2^j * mass I.p clients
    linarith only [count, mul_le_mul_of_nonneg_left sz b.ha]

/-- Empty the current mass interval, stopping early if below the global
cutoff. A batch that crosses several intervals is charged only at its start. -/
theorem consume (b : Band I o A β T L j s) {l : List V} (sub : l.Sublist s)
    (cap : mass I.p l ≤ top T L j h) :
    ∃ (zs : List (Call V)) (rest : List V),
      (∀ z ∈ zs, Good I o A β T (top T L j h) j h z) ∧
      (∀ z ∈ zs, z.removed = mass I.p z.clients) ∧
      rest.Sublist l ∧ (zs.flatMap Call.clients ++ rest).Perm l ∧
      mass I.p l = removed zs + mass I.p rest ∧
      (mass I.p rest < cutoff T L ∨ mass I.p rest ≤ top T L j (h+1)) := by
  by_cases stop : mass I.p l < cutoff T L ∨ mass I.p l ≤ top T L j (h+1)
  · exact ⟨[], l, by simp, by simp, .refl _, .refl _, by simp [removed], stop⟩
  obtain ⟨z, rem, good, _, exact_mass, ss, shrink, perm, eq⟩ :=
    take_one b sub (le_of_not_gt (fun h => stop (.inl h))) cap
      (lt_of_not_ge (fun h => stop (.inr h)))
  have smaller := mass_mono I.pos (ss.nodup (sub.nodup b.nd)) ss.subset
  obtain ⟨zs, rest, all, exact_more, sub', perm', eq', final⟩ :=
    consume b (ss.trans sub) (smaller.trans cap)
  refine ⟨z :: zs, rest, ?_, ?_, sub'.trans ss, ?_, ?_, final⟩
  · simpa only [List.forall_mem_cons] using And.intro good all
  · simpa only [List.forall_mem_cons] using And.intro exact_mass exact_more
  · rw [List.flatMap_cons, List.append_assoc]
    exact (perm'.append_left _).trans perm
  · rw [removed, add_assoc, ← eq', eq]
termination_by l.length

omit [DecidableEq V] in
theorem join_eq {f g : ℕ → List V} (eq : ∀ h < H, f h = g h) :
    join f H = join g H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    rw [join, join, ih (fun h hh => eq h (by omega)), eq H (by omega)]

/-- The finite certificate for the first H layers of a single band. -/
structure Packed (I : Instance V) (o : V) (A β T L : ℝ) (j H : ℕ)
    (s : List V) (zs : ℕ → List (Call V)) (rest : List V) : Prop where
  pos : ∀ h < H, 0 < top T L j h
  good : ∀ h < H, ∀ z ∈ zs h, Good I o A β T (top T L j h) j h z
  exact_mass : ∀ h < H, ∀ z ∈ zs h, z.removed = mass I.p z.clients
  budget : ∀ h < H, removed (zs h) ≤ top T L j h
  residual : rest.Sublist s
  complete : (join (fun h => (zs h).flatMap Call.clients) H ++ rest).Perm s

/-- Process H successive intervals and retain the exact client permutation. -/
theorem cover_prefix (b : Band I o A β T L j s) (H : ℕ) :
    ∃ (zs : ℕ → List (Call V)) (rest : List V), Packed I o A β T L j H s zs rest ∧
      (mass I.p rest < cutoff T L ∨ mass I.p rest ≤ top T L j H) := by
  induction H with
  | zero =>
    exact ⟨fun _ => [], s, ⟨by simp, by simp, by simp, by simp, .refl _, .refl _⟩,
      .inr b.initial⟩
  | succ H ih =>
    obtain ⟨zs, l, pack, hall⟩ := ih
    have layer :
        ∃ (new : List (Call V)) (rest : List V),
          (∀ z ∈ new, Good I o A β T (top T L j H) j H z) ∧
          (∀ z ∈ new, z.removed = mass I.p z.clients) ∧
          removed new ≤ top T L j H ∧ rest.Sublist l ∧
          (new.flatMap Call.clients ++ rest).Perm l ∧
          (mass I.p rest < cutoff T L ∨ mass I.p rest ≤ top T L j (H+1)) := by
      rcases hall with done | cap
      · exact ⟨[], l, by simp, by simp, (b.top_pos H).le, .refl _, .refl _, .inl done⟩
      · obtain ⟨new, rest, good, exact_mass, ss, perm, eq, final⟩ :=
          consume b pack.residual cap
        exact ⟨new, rest, good, exact_mass,
          by linarith only [eq, cap, mass_nonneg I.pos rest], ss, perm, final⟩
    obtain ⟨new, rest, good, exact_mass, limit, ss, perm, final⟩ := layer
    let more := fun h => if h = H then new else zs h
    have old (h : ℕ) (lt : h < H) : more h = zs h := if_neg lt.ne
    have atH : more H = new := if_pos rfl
    refine ⟨more, rest, ⟨fun h _ => b.top_pos h, ?_, ?_, ?_, ss.trans pack.residual, ?_⟩,
      final⟩
    · intro h hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt | rfl
      · rw [old h lt]; exact pack.good h lt
      · rw [atH]; exact good
    · intro h hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt | rfl
      · rw [old h lt]; exact pack.exact_mass h lt
      · rw [atH]; exact exact_mass
    · intro h hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt | rfl
      · rw [old h lt]; exact pack.budget h lt
      · rw [atH]; exact limit
    · have eq : join (fun h => (more h).flatMap Call.clients) H =
          join (fun h => (zs h).flatMap Call.clients) H := by
        apply join_eq
        intro h lt
        rw [old h lt]
      rw [join, eq, atH, List.append_assoc]
      exact (perm.append_left _).trans pack.complete

/-- The prices of all calls in the band, before the service of the residual. -/
theorem Packed.cost {zs : ℕ → List (Call V)} {rest : List V}
    (pack : Packed I o A β T L j H s zs rest)
    (ha : 0 ≤ A) (hb : 0 ≤ β) (ht : 0 ≤ T) :
    depotCost I o (join (fun h => (zs h).flatMap Call.clients) H)
      ≤ 260 * β * A * T * r^j := by
  have hr := rpos
  have bound (h : ℕ) (hh : h < H) :
      depotCost I o ((zs h).flatMap Call.clients) ≤ 26*β*A*T*r^j*r^h := by
    have e := Budget.layer I o ha hb ht (pack.pos h hh) (zs h)
      (pack.good h hh) (pack.budget h hh)
    rw [pow_add, ← mul_assoc] at e
    exact e
  exact (sum_geometric I o (fun h => (zs h).flatMap Call.clients) H
    (by positivity : 0 ≤ 26*β*A*T*r^j) bound).trans_eq (by ring)

/-- A full bucket with the shape of Budget.Cover on the band index j. -/
theorem exhaust (b : Band I o A β T L j s) (depth : top T L j H < cutoff T L) :
    ∃ (zs : ℕ → List (Call V)) (rest : List V),
      Packed I o A β T L j H s zs rest ∧ mass I.p rest < cutoff T L ∧
      depotCost I o (join (fun h => (zs h).flatMap Call.clients) H)
        ≤ 260 * β * A * T * r^j := by
  obtain ⟨zs, rest, pack, stop⟩ := cover_prefix b H
  exact ⟨zs, rest, pack, stop.elim id (fun hi => hi.trans_lt depth),
    pack.cost b.ha b.hb b.ht.le⟩

/-- A depth uniform across bands. -/
theorem depth_sufficient (ht : 0 < T) (hl : 0 < L) (h : L^9 < 2^H) (j : ℕ) :
    top T L j H < cutoff T L := by
  have h2 : L^9 < 2^j * 2^H :=
    h.trans_le (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  unfold top cutoff
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_lt_mul_of_pos_left h2 (pow_pos ht 2)]

/-- For integer L, a concrete finite depth with no separate growth hypothesis. -/
def depth (n : ℕ) : ℕ := Nat.log 2 (n^9) + 1

theorem depth_ok (ht : 0 < T) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    top T n j (depth n) < cutoff T n := by
  apply depth_sufficient ht (Nat.cast_pos.mpr hn)
  have e : n^9 < 2^(depth n) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  exact_mod_cast e

omit [DecidableEq V] in
/-- Initial mass bound from the band upper probability and the population limit. -/
theorem initial_bound (ht : 0 < T) (length : (s.length : ℝ) ≤ T^3 * L)
    (upper : ∀ v ∈ s, I.p v ≤ 1/(T*2^j)) :
    mass I.p s ≤ top T L j 0 := by
  have le := mass_cap upper
  rw [← mul_div_assoc, mul_one] at le
  apply le.trans
  unfold top
  rw [pow_zero, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right length (by positivity : (0:ℝ) ≤ 2^j)]

end Gap.Dyadic
