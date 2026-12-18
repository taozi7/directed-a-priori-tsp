import Gap
import Lean.Util.CollectAxioms

/-!
# Axiom audit

After building the project, run `lake env lean Audit.lean`. The audit checks
that every Lean source below the adjacent Gap directory is imported. It
selects declarations by their defining module, regardless of namespace.

Every public declaration is a root. Private and generated declarations
are checked too, apart from internal unsafe compiler artifacts such as
specializations. There is no filter on dependencies. The collector follows
types and bodies through all imports, sharing Lean's visited set across
roots to avoid retraversing mathlib for each theorem.
-/

#check Gap.adaptivity_gap
#check Gap.finite_bounds
#check Gap.upper_all
#print axioms Gap.adaptivity_gap
#print axioms Gap.finite_bounds
#print axioms Gap.upper_all
#print axioms Gap.Relabel.ratios_all
#print axioms Gap.Relabel.equal_ratios_all
#print axioms Gap.tight
#print axioms Gap.upper
#print axioms Gap.Target.batch
#print axioms Gap.Target.geometry
#print axioms Gap.Target.extraction
#print axioms Gap.Target.combine
#print axioms Gap.Target.good_probability
#print axioms Gap.Encoding.visits_batch
#print axioms Gap.Ranks.Network.integral_ranks
#print axioms Gap.Ranks.Cell.integral_routes
#print axioms Gap.Reset.restoration_fintype
#print axioms Gap.Cubic.cubic
#print axioms Gap.lowerEqual
#print axioms Gap.Model.sandwich

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let file := System.FilePath.mk (← getFileName)
  let base := (file.parent.getD ".") / "Gap"
  for path in ← base.walkDir do
    unless path.extension == some "lean" do continue
    let parts := (path.withExtension "").components.drop base.components.length
    let expected := parts.foldl Name.str `Gap
    unless env.header.moduleNames.contains expected do
      throwError "Missing import {expected} for {path}"

  let allow : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut checked := 0
  let mut visible := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Gap).isPrefixOf mod do continue
    modules := modules + 1
    for info in data.constants do
      let decl := info.name
      if decl.isInternal && info.isUnsafe then continue
      unless decl.isInternal do visible := visible + 1
      let (_, next) := ((CollectAxioms.collect decl).run env).run state
      for ax in next.axioms do
        unless allow.contains ax do
          throwError "Forbidden axiom {ax} in the dependencies of {decl} from {mod}"
      state := next
      checked := checked + 1
  if visible == 0 then throwError "No public project declarations found"
  logInfo m!"Checked {checked} declarations across {modules} modules, including {visible} public declarations."
  logInfo m!"Transitive axioms found {state.axioms}"
