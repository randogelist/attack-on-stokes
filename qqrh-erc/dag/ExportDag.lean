import Lean

/- Adapted from Prince Anand's ExportDag for Lean 4.33.0. Preserve the
   type/value graph and prefix boundary. Reject absent declarations. -/
open Lean

set_option maxHeartbeats 0

private def jsonEscape (s : String) : String :=
  (Json.str s).compress

private def jsonStrArray (xs : Array String) : String :=
  "[" ++ String.intercalate "," (xs.toList.map jsonEscape) ++ "]"

private def declKind (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "def"
  | .thmInfo _    => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "rec"

private def isSkipped (n : Name) (skipPrefixes : Array String) : Bool :=
  let s := n.toString
  skipPrefixes.any fun p =>
    !p.isEmpty && (s == p || s.startsWith (p ++ "."))

private def splitCsv (s : String) : Array String :=
  if s.trimAscii.toString.isEmpty then #[]
  else (s.splitOn ",").toArray.map (fun t => t.trimAscii.toString) |>.filter (!·.isEmpty)

private def moduleNameOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let names := env.header.modules
    if h : idx.toNat < names.size then
      names[idx.toNat].module.toString
    else
      "<unknown>"
  | none => "<local>"

private def exprUsed (e : Expr) : NameSet :=
  e.foldConsts {} fun c s => s.insert c

private def valueUsed? (ci : ConstantInfo) : Option NameSet :=
  match ci.value? (allowOpaque := true) with
  | some v => some (exprUsed v)
  | none   => none

private def usage : String :=
  "Usage: lake env lean --run ExportDag.lean -- <RootModule> <Decl1,Decl2,...> <out.json> [skipPrefixesCsv]\n" ++
  "Example:\n" ++
  "  lake env lean --run ExportDag.lean -- MyProject.Target target_theorem dag.json Init,Std,Lean,Mathlib\n"

def main (args : List String) : IO UInt32 := do
  let cleaned := match args with
    | "--" :: rest => rest
    | rest => rest
  let rootModStr :: rootsCsv :: outPath :: more := cleaned
    | IO.eprintln usage
      return 1
  if more.length > 1 then
    IO.eprintln usage
    return 1
  let skipCsv := more.head?.getD ""

  let rootMod := rootModStr.toName
  let rootNames := (splitCsv rootsCsv).map String.toName
  let skipPrefixes := splitCsv skipCsv

  if rootNames.isEmpty then
    IO.eprintln "Error: at least one root declaration name is required."
    return 1

  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := rootMod }] {}

  -- Verify roots exist
  let mut missing : Array String := #[]
  for r in rootNames do
    if (env.find? r).isNone then
      missing := missing.push r.toString
  if !missing.isEmpty then
    IO.eprintln s!"Error: root declaration(s) not found in {rootModStr}: {missing}"
    return 2

  if rootsCsv == "QQRHPrimeRootArithmetic.PartA.partAB" then
    let some (.thmInfo th) := env.find? rootsCsv.toName
      | throw <| IO.userError "Expected the Part A/B theorem"
    unless th.levelParams.isEmpty && th.type == mkConst ("RiemannHypothesis".toName) do
      throw <| IO.userError "Expected exactly RiemannHypothesis"
    IO.println "QQRH_DAG_TYPE QQRHPrimeRootArithmetic.PartA.partAB : RiemannHypothesis"

  if rootsCsv == "RHRed.Twist.viaPaired" then
    let some (.thmInfo th) := env.find? rootsCsv.toName
      | throw <| IO.userError "Expected the viaPaired theorem"
    unless rootModStr == "RHRed.FitRoute" && th.levelParams.isEmpty &&
        th.type == mkConst ("RiemannHypothesis".toName) do
      throw <| IO.userError "Expected exactly RiemannHypothesis"
    IO.println "VIA_TYPE RHRed.Twist.viaPaired : RiemannHypothesis"
    -- Same traversal as #print axioms. No namespace or module exclusions.
    let (axs, _) ← CoreM.toIO (Lean.collectAxioms rootsCsv.toName)
      { fileName := "<viaPaired>", fileMap := default } { env := env }
    let names := (axs.map (·.toString)).qsort (· < ·)
    IO.println s!"VIA_AXIOMS {jsonStrArray names}"
    unless names == #["Classical.choice", "Quot.sound", "propext"] do
      throw <| IO.userError "Unexpected viaPaired axioms"

  -- Incremental BFS JSON serialization.
  let h ← IO.FS.Handle.mk outPath .write
  h.putStr "{\"root_module\":"
  h.putStr (jsonEscape rootModStr)
  h.putStr ",\"roots\":"
  h.putStr (jsonStrArray (rootNames.map (·.toString)))
  h.putStr ",\"skip_prefixes\":"
  h.putStr (jsonStrArray skipPrefixes)
  h.putStr ",\"nodes\":["

  let mut visited : NameSet := {}
  let mut queue : Array Name := #[]
  let mut qIdx : Nat := 0
  let mut firstNode := true
  let mut nodeCount : Nat := 0
  let mut edgeCount : Nat := 0

  let mut axiomsSet : Std.HashSet String := {}
  let mut extSet : Std.HashSet String := {}
  let mut modCounts : Std.HashMap String Nat := {}
  let mut modDeps : Std.HashMap String (Std.HashSet String) := {}

  for r in rootNames do
    if (env.find? r).isSome && !visited.contains r then
      visited := visited.insert r
      queue := queue.push r

  while qIdx < queue.size do
    let cur := queue[qIdx]!
    qIdx := qIdx + 1
    match env.find? cur with
    | none => throw <| IO.userError s!"Unresolved declaration {cur}"
    | some ci =>
      let modName := moduleNameOf env cur
      let kind := declKind ci
      if kind == "axiom" then
        axiomsSet := axiomsSet.insert cur.toString

      modCounts := modCounts.insert modName ((modCounts.getD modName 0) + 1)

      let typeDeps := exprUsed ci.type
      let valDeps := (valueUsed? ci).getD {}
      let mut allDeps : NameSet := typeDeps
      for d in valDeps do
        allDeps := allDeps.insert d

      let mut keptDeps : Array String := #[]
      let mut extDepsHere : Array String := #[]
      let mut curModDeps := modDeps.getD modName {}

      for d in allDeps do
        if d == cur then continue
        let dMod := moduleNameOf env d
        if isSkipped d skipPrefixes || isSkipped dMod.toName skipPrefixes then
          extSet := extSet.insert d.toString
          extDepsHere := extDepsHere.push d.toString
          if let some dci := env.find? d then
            if declKind dci == "axiom" then
              axiomsSet := axiomsSet.insert d.toString
        else
          keptDeps := keptDeps.push d.toString
          edgeCount := edgeCount + 1
          if dMod != modName then
            curModDeps := curModDeps.insert dMod
          if !visited.contains d then
            visited := visited.insert d
            queue := queue.push d

      modDeps := modDeps.insert modName curModDeps

      if !firstNode then h.putStr ","
      firstNode := false
      nodeCount := nodeCount + 1

      let depJson := jsonStrArray keptDeps
      let extCountJson := extDepsHere.size
      h.putStr s!"\{\"name\":{jsonEscape cur.toString},\"kind\":{jsonEscape kind},\"module\":{jsonEscape modName},\"deps\":{depJson},\"external_dep_count\":{extCountJson}}"

  h.putStr "],\"modules\":["
  let mut firstMod := true
  for (m, cnt) in modCounts.toList do
    if !firstMod then h.putStr ","
    firstMod := false
    let depsArr := (modDeps.getD m {}).toList.toArray.qsort (· < ·)
    h.putStr s!"\{\"module\":{jsonEscape m},\"decl_count\":{cnt},\"imports_in_cone\":{jsonStrArray depsArr}}"

  let axiomsArr := axiomsSet.toList.toArray.qsort (· < ·)
  let extArr := extSet.toList.toArray.qsort (· < ·)
  h.putStr s!"],\"axioms\":{jsonStrArray axiomsArr}"
  h.putStr s!",\"external_boundary_count\":{extArr.size}"
  h.putStr s!",\"summary\":\{\"nodes\":{nodeCount},\"edges\":{edgeCount},\"modules\":{modCounts.size},\"axioms\":{axiomsArr.size}}}\n"
  h.flush

  IO.println s!"Exported DAG to {outPath}: {nodeCount} nodes, {edgeCount} edges, {modCounts.size} modules, {axiomsArr.size} axioms, {extArr.size} external boundary decls."
  return 0
