import Shakatol
import Lean

/-!
Native diagnostic for the declaration `Shakatol.SHAKATOL`. The legacy module
header above deliberately loads private olean data, including theorem bodies.
A row is [ID, name, kind, module, type references, value references,
structural references]. References are IDs. The structural field includes
kernel inductive-family and recursor metadata. Repeated/cyclic references
share a single row. The footer counts the three edge lists separately.
-/

open Lean Elab Command

namespace ShakatolFlatten

private def rootName : Name := `Shakatol.SHAKATOL

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

-- FoldConsts visits explicit constants, but skips the owner name of .proj
-- nodes and the types implicit in literals. Include those here as well.
private def expressionRefs (expr : Expr) : IO NameSet := do
  let refs ← IO.mkRef expr.getUsedConstantsAsSet
  expr.forEach fun e => do
    match e with
    | .proj owner _ _ => refs.modify fun s => s.insert owner
    | .lit (.natVal _) => refs.modify fun s => s.insert `Nat
    | .lit (.strVal _) => refs.modify fun s => s.insert `String
    | _ => pure ()
  refs.get

private def structuralRefs (info : ConstantInfo) : IO NameSet := do
  match info with
  | .inductInfo v =>
    return (NameSet.ofList (v.all ++ v.ctors)).filter fun n => n != info.name
  | .ctorInfo v => return ({} : NameSet).insert v.induct
  | .recInfo v =>
    let mut names := NameSet.ofList v.all
    for rule in v.rules do
      names := (names.insert rule.ctor) ++ (← expressionRefs rule.rhs)
    return names
  | _ => return {}

private structure Names where
  ordered : Array Name := #[]
  ids : NameMap Nat := {}

private def numberRefs (refs : NameSet) (names : Names) : Array Nat × Names := Id.run do
  let mut output := #[]
  let mut registry := names
  for name in refs.toArray.qsort Name.lt do
    if let some id := registry.ids.find? name then
      output := output.push id
    else
      let id := registry.ordered.size
      registry := { ordered := registry.ordered.push name, ids := registry.ids.insert name id }
      output := output.push id
  return (output, registry)

private structure ProjectNode where
  id : Nat
  name : Name
  category : String
  origin : Name
  typeIds : Array Nat
  valueIds : Array Nat
  extraIds : Array Nat

private def isProjectModule (origin : Name) : Bool :=
  origin == `Shakatol || (`LeanPaper.ExternalPi : Name).isPrefixOf origin

private def emitSummary (names : Names) (project : Array ProjectNode)
    (projectIds : Std.HashSet Nat) (footer : Json) : CommandElabM Unit := do
  let some root := project[0]? | throwError "SHAKATOL_SUMMARY_ERROR: missing root"
  unless root.id == 0 && root.name == rootName do
    throwError "SHAKATOL_SUMMARY_ERROR: unexpected first project node"
  let refNames := fun (refs : Array Nat) => refs.map fun i =>
    Json.arr #[toJson i, toJson (toString names.ordered[i]!)]
  let rootRefs := Json.mkObj [("type", Json.arr (refNames root.typeIds)),
    ("value", Json.arr (refNames root.valueIds)), ("structural", Json.arr (refNames root.extraIds))]
  let mut projectEdges := 0
  let mut keptEdges := 0
  let mut bytes := 0
  let mut rows : Array Json := #[]
  -- Give SHAKATOL's own declarations priority over the vendored provider.
  let ordered := project.filter (fun p => p.origin == `Shakatol) ++
    project.filter (fun p => p.origin != `Shakatol)
  for node in ordered do
    let ts := node.typeIds.filter fun id => projectIds.contains id
    let vs := node.valueIds.filter fun id => projectIds.contains id
    let ss := node.extraIds.filter fun id => projectIds.contains id
    let n := ts.size + vs.size + ss.size
    projectEdges := projectEdges + n
    let row := Json.arr #[toJson node.id, toJson (toString node.name), toJson node.category,
      toJson (toString node.origin), toJson ts, toJson vs, toJson ss]
    let rowBytes := row.compress.utf8ByteSize + 1
    if bytes + rowBytes ≤ 20 * 1024 then
      rows := rows.push row
      bytes := bytes + rowBytes
      keptEdges := keptEdges + n
  let summary := Json.mkObj [("version", toJson (1 : Nat)), ("root", toJson (toString rootName)),
    ("fullGraph", footer), ("rootRefs", rootRefs), ("projectNodeCount", toJson project.size),
    ("projectEdgeCount", toJson projectEdges), ("includedNodeCount", toJson rows.size),
    ("includedEdgeRefs", toJson keptEdges), ("truncated", toJson (rows.size != project.size)),
    ("rows", Json.arr rows)]
  let message := "SHAKATOL_FLAT_SUMMARY " ++ summary.compress
  unless message.utf8ByteSize < 30 * 1024 do
    throwError "SHAKATOL_SUMMARY_ERROR: exact root and counts exceed the compact log budget"
  logInfo message

/-- Emit the full v1 declaration graph, or its bounded native summary. -/
def emitTree (compact : Bool) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let kernel := env.checked.get
  let some (.thmInfo _) := kernel.find? rootName
    | throwError "SHAKATOL_FLAT_ERROR: theorem body for Shakatol.SHAKATOL is unavailable"
  let modules := env.header.moduleNames
  let mut names : Names := { ordered := #[rootName], ids := ({} : NameMap Nat).insert rootName 0 }
  let mut cursor := 0
  let mut edges := 0
  let mut axioms : Array String := #[]
  let mut lines : Array String := #[]
  let mut project : Array ProjectNode := #[]
  let mut projectIds : Std.HashSet Nat := {}
  let header := Json.mkObj [("root", toJson rootName.toString), ("version", toJson (1 : Nat))]
  unless compact do logInfo ("SHAKATOL_FLAT_BEGIN " ++ header.compress)
  while cursor < names.ordered.size do
    let name := names.ordered[cursor]!
    let some info := kernel.find? name
      | throwError m!"SHAKATOL_FLAT_ERROR: missing declaration {name}"
    let typeSet ← liftIO (expressionRefs info.type)
    let mut valueSet : NameSet := {}
    if let some value := info.value? (allowOpaque := true) then
      valueSet ← liftIO (expressionRefs value)
    let extraSet ← liftIO (structuralRefs info)
    let (typeIds, afterType) := numberRefs typeSet names
    let (valueIds, afterValue) := numberRefs valueSet afterType
    let (extraIds, afterExtra) := numberRefs extraSet afterValue
    names := afterExtra
    edges := edges + typeIds.size + valueIds.size + extraIds.size
    if info.isAxiom then axioms := axioms.push name.toString
    let some idx := env.getModuleIdxFor? name
      | throwError m!"SHAKATOL_FLAT_ERROR: no origin module for {name}"
    let some origin := modules[idx.toNat]?
      | throwError m!"SHAKATOL_FLAT_ERROR: invalid origin module for {name}"
    if compact then
      if isProjectModule origin then
        projectIds := projectIds.insert cursor
        project := project.push ⟨cursor, name, kind info, origin, typeIds, valueIds, extraIds⟩
    else
      let row := Json.arr #[toJson cursor, toJson name.toString, toJson (kind info),
        toJson origin.toString, toJson typeIds, toJson valueIds, toJson extraIds]
      lines := lines.push ("SHAKATOL_FLAT_NODE " ++ row.compress)
    cursor := cursor + 1
    if lines.size == 64 then
      logInfo (String.intercalate "\n" lines.toList)
      lines := #[]
  if !lines.isEmpty then logInfo (String.intercalate "\n" lines.toList)
  let reported ← Lean.collectAxioms rootName
  let footer := Json.mkObj [("nodes", toJson cursor), ("edges", toJson edges),
    ("axioms", toJson axioms), ("reportedAxioms", toJson (reported.map fun n => toString n))]
  if compact then
    emitSummary names project projectIds footer
  else
    logInfo ("SHAKATOL_FLAT_END " ++ footer.compress)

end ShakatolFlatten
