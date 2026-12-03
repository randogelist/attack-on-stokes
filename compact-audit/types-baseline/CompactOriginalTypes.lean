import Mathlib
import Main
import Lean
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let ns := (← IO.FS.readFile "/var/tmp/ahvr-tree-compact-reduction/types-baseline/decls").splitOn "\n"
  for n in ns do
    if n.isEmpty then continue
    let env ← getEnv
    let some ci := env.find? n.toName | throwError "missing {n}"
    let nm := Name.str `CompactTypeSnapshot n
    addDecl <| .axiomDecl {name := nm, levelParams := ci.levelParams, type := ci.type, isUnsafe := ci.isUnsafe}
