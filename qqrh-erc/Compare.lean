import CountExport
open Lean

/- Only the environment and immutable recursor index are shared. -/
def measureOne (env : Environment) (idx : NameMap NameSet) (root : Name) : IO Unit := do
  let some (.thmInfo _) := env.find? root
    | throw <| IO.userError s!"not a theorem: {root}"
  -- The large root used about 94M expressions in prior runs. Reserve its
  -- final table once. Controls and index construction stay small.
  let hint := if root == `QQRHPrimeRootArithmetic.Compact.partAB then 96000000 else 1024
  let start ← IO.monoMsNow
  M.run env do
    modify fun st => { st with
      recursorMap := idx
      noMDataExprs := {}
      visitedExprs := Std.HashMap.emptyWithCapacity hint }
    dumpMetadata
    dumpConstant root
    let st ← get
    let names := st.visitedNames.size - 1
    let levels := st.visitedLevels.size - 1
    let exprs := st.visitedExprs.size
    unless st.visitedConstants.contains root && st.visitedNames.contains root &&
           st.records == 1 + names + levels + exprs + st.declarations do
      throw <| IO.userError s!"record accounting failed for {root}"
    let ms := (← IO.monoMsNow) - start
    let axs := String.intercalate "," (st.seenAxioms.toList.map toString)
    IO.println s!"QQRH_COUNT theorem={root} records={st.records} names={names} levels={levels} exprs={exprs} declaration_records={st.declarations} traversal_ms={ms} axioms=#[{axs}]"
    (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (mods, rest) := args.span (· != "--")
  let imports := mods.toArray.map fun m => { module := Syntax.decodeNameLit ("`" ++ m) |>.get! }
  let beforeImport ← IO.monoMsNow
  let env ← importModules imports {}
  let imported ← IO.monoMsNow
  if mods.contains "QQRHReduced" || mods.contains "QQRHCompact" then
    let candidate := if mods.contains "QQRHCompact" then `QQRHPrimeRootArithmetic.Compact else `QQRHPrimeRootArithmetic.Reduced
    for leaf in ["partA", "partAB", "unified"] do
      let a := Name.str `QQRHPrimeRootArithmetic.PartA leaf
      let b := Name.str candidate leaf
      let some (.thmInfo old) := env.find? a | throw <| IO.userError s!"missing {a}"
      let some (.thmInfo newThm) := env.find? b | throw <| IO.userError s!"missing {b}"
      unless old.type == newThm.type do
        throw <| IO.userError s!"different statements for {leaf}"
      IO.eprintln s!"QQRH_SAME_TYPE {leaf}"
  if mods.contains "QQRHCompact" then
    let some (.thmInfo a) := env.find? `QQRHPrimeRootArithmetic.PartB.partB
      | throw <| IO.userError "missing reference Part B"
    let some (.thmInfo b) := env.find? `QQRHPrimeRootArithmetic.Compact.partB
      | throw <| IO.userError "missing candidate Part B"
    unless a.type == b.type do throw <| IO.userError "different Part B statements"
    IO.eprintln "QQRH_SAME_TYPE partB"
  let checked ← IO.monoMsNow
  let idx ← M.run env do
    initState env
    return (← get).recursorMap
  let ready ← IO.monoMsNow
  if mods.contains "QQRHCompact" then
    IO.eprintln s!"QQRH_SETUP imports_ms={imported - beforeImport} types_ms={checked - imported} recursors_ms={ready - checked}"
  for s in rest.drop 1 do
    let beforeRoot ← IO.monoMsNow
    measureOne env idx (Syntax.decodeNameLit ("`" ++ s) |>.get!)
    if mods.contains "QQRHCompact" then
      IO.eprintln s!"QQRH_ROOT_WALL theorem={s} including_cleanup_ms={(← IO.monoMsNow) - beforeRoot}"
