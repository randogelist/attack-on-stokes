import CompactSnapshot
import OldAdelicData
import Lean

open Lean Meta Elab Command

set_option Elab.async false
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let mut aliases : Std.HashMap String String := {}
  let mut targets : Std.HashSet String := {}
  for line in (← IO.FS.lines "compact-matcher-renames.tsv") do
    let [old, newName] := line.splitOn "\t" | throwError "invalid matcher row: {line}"
    if aliases.contains old || targets.contains newName then throwError "duplicate matcher: {line}"
    aliases := aliases.insert old newName
    targets := targets.insert newName
  unless aliases.size == 13 do throwError "expected 13 matcher pairs"
  let names ← IO.FS.lines "original-names.txt"
  unless names.size == 19214 do throwError "expected 19214 declarations, found {names.size}"
  let mut renamed : Nat := 0
  for old in names do
    let newName := aliases.getD old old
    let ci ← getConstInfo newName.toName
    -- The compiler renumbered private proof auxiliaries appearing in this equation's type.
    let snapshot := if old == "adelicSum.eq_1" then `OldAdelicEquation else Name.str `CompactTypeSnapshot old
    let original ← getConstInfo snapshot
    unless ci.levelParams.length == original.levelParams.length do
      throwError "universe parameters differ: {old}"
    let us := ci.levelParams.map Level.param
    let t := original.type.instantiateLevelParams original.levelParams us
    unless ← withTransparency .all <| isDefEq t ci.type do
      throwError "type differs: {old} -> {newName}"
    if newName != old then renamed := renamed + 1
    if old == "adelicSum.eq_1" then
      addDecl <| .thmDecl {
        name := `OriginalAdelicEquationVerified
        levelParams := ci.levelParams
        type := t
        value := mkConst ci.name us
      }
  unless renamed == 13 do throwError "baseline contained {renamed} renamed matchers, expected 13"
  logInfo m!"Verified {names.size} baseline declaration types, including {renamed} renamed matchers"

run_cmd do
  let expected := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [`LFunction_ne_zero_of_half_lt_re, `LFunction_eq_zero_re_of_isPrimitive,
            `LFunction_eq_zero_re, `riemannHypothesis, `riemannZeta_eq_zero_re] do
    let axioms ← Lean.collectAxioms n
    unless axioms.size == expected.length && expected.all (fun a => axioms.contains a) do
      throwError "{n}: unexpected axiom set {axioms}"
    logInfo m!"{n}: {axioms}"
