import CompactOriginalTypes
import Lean
open Lean Meta Elab Command
set_option Elab.async false
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let input ← IO.FS.readFile "/var/tmp/ahvr-tree-compact-reduction/compact-matcher-renames.tsv"
  let mut count : Nat := 0
  for line in input.splitOn "\n" do
    if line.isEmpty then continue
    let [old, new] := line.splitOn "\t" | throwError "bad TSV"
    let o ← getConstInfo (Name.str `CompactTypeSnapshot old)
    let n ← getConstInfo new.toName
    let us := n.levelParams.map Level.param
    let t := o.type.instantiateLevelParams o.levelParams us
    unless o.levelParams.length == us.length do throwError s!"universe mismatch at {old}"
    unless ← withTransparency .all <| isDefEq t n.type do throwError s!"type mismatch at {old}"
    count := count + 1
  unless count == 13 do throwError "expected thirteen"
  logInfo m!"All {count} original generated matcher types are definitionally equal under the verified new names"
