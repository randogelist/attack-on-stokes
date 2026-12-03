import Main
import Mathlib
import Lean

open Lean Elab Command

-- Diagnostic axioms serialize the original declaration types into a separate module.
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let original ← getEnv
  let names ← IO.FS.Handle.mk "original-names.txt" .write
  let mut seen : NameSet := {}
  for i in [:original.header.moduleNames.size] do
    let m := original.header.moduleNames[i]!.toString
    if m == "Main" || m == "Statements" || m.startsWith "Lib." || m.startsWith "New." then
      for ci in original.header.moduleData[i]!.constants do
        let n := ci.name.toString
        unless seen.contains ci.name || n.startsWith "_private" || n.contains "._" do
          seen := seen.insert ci.name
          names.putStrLn n
          addDecl <| .axiomDecl {
            name := Name.str `CompactTypeSnapshot n
            levelParams := ci.levelParams
            type := ci.type
            isUnsafe := ci.isUnsafe
          }
