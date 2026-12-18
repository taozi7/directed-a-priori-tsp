import Gap.Model
import Gap.Windows
noncomputable section
namespace Gap.Windows
variable {V : Type}

theorem perm_mass (p : V → ℝ) {l r : List V} (h : l.Perm r) : mass p l = mass p r := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [mass, mass, ih]
  | swap x y l => simp only [mass, add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem peel (p : V → ℝ) {l s : List V} (nd : s.Nodup) (nl : l.Nodup) (sub : l ⊆ s) :
    ∃ r, r.Sublist s ∧ (l ++ r).Perm s ∧ mass p s = mass p l + mass p r := by
  classical
  let pick := fun x => decide (x ∈ l)
  have h : l.Perm (s.filter pick) := by
    apply (List.perm_ext_iff_of_nodup nl (nd.filter pick)).mpr
    intro x
    simp only [List.mem_filter, pick, decide_eq_true_eq]
    exact ⟨fun a => ⟨sub a, a⟩, fun a => a.2⟩
  have eq := (h.append_right _).trans (List.filter_append_perm pick s)
  exact ⟨_, List.filter_sublist, eq, (perm_mass p eq).symm.trans (mass_append ..)⟩
end Gap.Windows
