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

private def emitTree : CommandElabM Unit := do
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
  let header := Json.mkObj [("root", toJson rootName.toString), ("version", toJson (1 : Nat))]
  logInfo ("SHAKATOL_FLAT_BEGIN " ++ header.compress)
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
  logInfo ("SHAKATOL_FLAT_END " ++ footer.compress)

run_cmd emitTree

end ShakatolFlatten
