/- Leaner 03. Adapted from Anand's ExportDag traversal for QQRH.
   Replay QQRHCompact against its imports, then trace the actual proof.
   The graph includes constructor and inductive families, hence may have cycles. -/
import Lean
import Lean.Replay

open Lean

set_option maxHeartbeats 0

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

-- Core's compiled fold deduplicates all constants. Collect projection
-- owners separately: the fold visits a projection's operand but ignores
-- its owner. The projection scan must also traverse nested projections.
private def references (e : Expr) : IO (Array Name) := do
  let constNames := e.getUsedConstants
  if (e.find? Expr.isProj).isNone then return constNames
  let owners ← IO.mkRef ({} : Std.HashSet Name)
  e.forEachWhere Expr.isProj fun t => do
    if let .proj n _ _ := t then owners.modify (·.insert n)
  let mut result := constNames
  for n in (← owners.get).toArray do
    if !constNames.contains n then result := result.push n
  return result

private def dependencies (ci : ConstantInfo) : IO NameSet := do
  let mut ds : NameSet := {}
  for n in (← references ci.type) do ds := ds.insert n
  if let some v := ci.value? (allowOpaque := true) then
    for n in (← references v) do ds := ds.insert n
  match ci with
  | .ctorInfo c => ds := ds.insert c.induct
  | .inductInfo i =>
    for n in (i.all ++ i.ctors) do ds := ds.insert n
  | .recInfo r =>
    for n in r.all do ds := ds.insert n
    for rule in r.rules do
      ds := ds.insert rule.ctor
      for n in (← references rule.rhs) do ds := ds.insert n
  | _ => pure ()
  return ds

private def root := "QQRHPrimeRootArithmetic.Compact.partAB".toName
private def direct := "QQRHPrimeRootArithmetic.Compact.reflectCap".toName
private def cap := "QQRHGrid.cap".toName
private def watchNames : Array Name := #[root, direct, cap,
  "QQRHPrimeRootArithmetic.Compact.cofinal".toName,
  "QQRHPrimeRootArithmetic.Compact.partA".toName,
  "QQRHPrimeRootArithmetic.Compact.partB".toName]

private def traceProof (base checked : Environment) (outPath : String) : IO Unit := do
  let mods := base.header.moduleNames.map (fun n => n.toString)
  let kenv := checked.toKernelEnv
  let h ← IO.FS.Handle.mk outPath .write
  h.putStr "{\"root_module\":\"QQRHCompact\",\"roots\":["
  h.putStr (toJson root.toString).compress
  h.putStr "],\"skip_prefixes\":[],\"nodes\":[\n"
  let mut visited : Std.HashSet Name := {}
  visited := visited.insert root
  let mut queue := #[root]
  let mut pos := 0
  let mut edges := 0
  let mut axs : Array String := #[]
  let mut counts : Std.HashMap String Nat := {}
  let mut importsByMod : Std.HashMap String (Std.HashSet String) := {}
  while pos < queue.size do
    let cur := queue[pos]!
    let some ci := kenv.find? cur | throw <| IO.userError s!"missing declaration {cur}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe/partial in proof {cur}"
    let modOf := fun (n : Name) =>
      match base.getModuleIdxFor? n with
      | some idx => mods[idx.toNat]!
      | none => "QQRHCompact"
    let m := modOf cur
    if let .axiomInfo _ := ci then axs := axs.push cur.toString
    counts := counts.insert m (counts.getD m 0 + 1)
    let mut links := importsByMod.getD m {}
    let mut ds : Array String := #[]
    for d in (← dependencies ci) do
      if d == cur then continue
      ds := ds.push d.toString
      let md := modOf d
      if md != m then links := links.insert md
      if !visited.contains d then
        visited := visited.insert d
        queue := queue.push d
    importsByMod := importsByMod.insert m links
    if watchNames.contains cur then IO.println s!"QQRH_EDGES {cur} {ds}"
    if pos != 0 then h.putStr ",\n"
    h.putStr (Json.mkObj [("name", toJson cur.toString), ("kind", toJson (declKind ci)),
      ("module", toJson m), ("deps", toJson ds), ("external_dep_count", toJson (0 : Nat))]).compress
    edges := edges + ds.size
    pos := pos + 1
  for n in watchNames do
    unless visited.contains n do throw <| IO.userError s!"missing from root graph: {n}"
  for label in #["RHInterchange.directRH", "RHInterchange.fromFixedBound", "RHInterchange.fixedBound",
      "RHRed.Box.cap", "QQRHGrid.cap", "sorryAx", "Lean.trustCompiler"] do
    IO.println s!"QQRH_REACHABLE name={label} in_graph={visited.contains label.toName}"
  h.putStr "\n],\"modules\":["
  let mut firstMod := true
  for (m, count) in counts.toList do
    if !firstMod then h.putStr ","
    firstMod := false
    let links := (importsByMod.getD m {}).toList.toArray.qsort (· < ·)
    h.putStr (Json.mkObj [("module", toJson m), ("decl_count", toJson count),
      ("imports_in_cone", toJson links)]).compress
  axs := axs.qsort (· < ·)
  h.putStr "],\"axioms\":"
  h.putStr (toJson axs).compress
  h.putStr ",\"external_boundary_count\":0,\"summary\":"
  h.putStr (Json.mkObj [("nodes", toJson pos), ("edges", toJson edges),
    ("modules", toJson counts.size), ("axioms", toJson axs.size)]).compress
  h.putStrLn "}"
  h.flush
  IO.println s!"QQRH_GRAPH nodes={pos} edges={edges} modules={counts.size} local={counts.getD "QQRHCompact" 0} axioms={axs}"
  unless axs == #["Classical.choice", "Quot.sound", "propext"] do
    throw <| IO.userError "unexpected proof axioms"

def main (args : List String) : IO Unit := do
  let [file, outPath] := args | throw <| IO.userError "expected QQRHCompact.olean and output file"
  initSearchPath (← findSysroot)
  let parts ← readModuleDataParts #[System.FilePath.mk file]
  if parts.size != 1 then throw <| IO.userError "expected one non-module part"
  if h : 0 < parts.size then
    let (data, _) := parts[0]
    if data.isModule then throw <| IO.userError "split olean needs all module parts"
    let base ← importModules data.imports {}
    let mut localDecls : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do localDecls := localDecls.insert ci.name ci
    for n in watchNames do
      unless (base.find? n).isNone do throw <| IO.userError s!"already imported: {n}"
      let some (.thmInfo th) := localDecls[n]? | throw <| IO.userError s!"missing local theorem {n}"
      if n == root || n == direct then
        unless th.levelParams.isEmpty && th.type == mkConst ("RiemannHypothesis".toName) do
          throw <| IO.userError s!"unexpected RH statement {n}"
    IO.println s!"QQRH_REPLAY_BEGIN local_entries={localDecls.size} import_entries={data.imports.size}"
    let checked ← base.replay localDecls
    for n in watchNames do
      let some (.thmInfo th) := checked.toKernelEnv.find? n | throw <| IO.userError s!"not replayed {n}"
      let some (.thmInfo src) := localDecls[n]? | throw <| IO.userError s!"missing input {n}"
      unless th.type == src.type && th.value == src.value do throw <| IO.userError s!"changed theorem {n}"
      let .ok actual := Kernel.check checked {} th.value | throw <| IO.userError s!"recheck failed {n}"
      unless Kernel.isDefEqGuarded checked {} actual th.type do throw <| IO.userError s!"type mismatch {n}"
      IO.println s!"QQRH_RECHECKED {n}"
    traceProof base checked outPath
  else
    throw <| IO.userError "empty input"
