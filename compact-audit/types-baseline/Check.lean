import CompactOriginalTypes
import Lean
open Lean Meta Elab Command
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let ns := (← IO.FS.readFile "/var/tmp/ahvr-tree-compact-reduction/types-baseline/decls").splitOn "\n"
  let d ← IO.FS.Handle.mk "/var/tmp/ahvr-tree-compact-reduction/types-baseline/results" .write
  let env ← getEnv
  let mut checked : Nat := 0
  for n in ns do
    if n.isEmpty then continue
    let ci? := env.find? n.toName
    if ci?.isNone then
      d.putStrLn s!"Missing {n}"
      continue
    let ci := ci?.get!
    let nm := Name.str `CompactTypeSnapshot n
    let some c := env.find? nm | throwError "missing snapshot {n}"
    checked := checked + 1
    let us := ci.levelParams.map Level.param
    let ok := c.levelParams.length == us.length
    if !ok then d.putStrLn s!"Universes differ {n}" else
      let t := c.type.instantiateLevelParams c.levelParams us
      let ok ← withTransparency .all <| isDefEq t ci.type
      if !ok then d.putStrLn s!"Type differs {n}"
  logInfo m!"Compared {checked} public declaration types"

#print axioms LFunction_ne_zero_of_half_lt_re

#print axioms LFunction_eq_zero_re_of_isPrimitive

#print axioms LFunction_eq_zero_re

#print axioms riemannHypothesis

#print axioms riemannZeta_eq_zero_re
