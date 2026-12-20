import RHRed.RadialCheck
import RHRedPrimeRootDisc.Spine.Data
import RHRedPrimeRoot.Spine.Data

/-!
# Four radial proofs with a common data boundary

A is the imported control. B, C and D start from its pre-fold arithmetic
proof. The private helpers follow RHRed/RadialCheck.lean at d2d9a368,
with the new proof modules eligible for the same fold. The checkpoint
tools and the original control are unchanged. Counts are reachable
compound nodes. A single-theorem export is a separate measurement.
-/

namespace RHRedPrimeRootDisc.Compare
open Lean

private def proofAt (env : Environment) (n : Name) : CoreM TheoremVal := do
  let some (.thmInfo th) := env.find? n | throwError "Missing theorem {n}"
  return th

/-- Batches rename the two original theorems. Recover them by their exact
    statement in the pre-fold arithmetic graph. -/
private def findInput (env : Environment) (s : RHRed.Result) (orig : Name) : CoreM Name := do
  let th ← proofAt env orig
  let mut hits : Array Name := #[]
  for n in s.order do
    if let some (.thmInfo a) := env.find? n then
      if a.type == th.type then hits := hits.push n
  unless hits.size == 1 do throwError "Expected one input for {orig}, got {hits}"
  logInfo m!"PrimeRootDisc input {orig} at {hits[0]!}"
  return hits[0]!

private def replaceInput (s : RHRed.Result) (root dest source replacement : Name) :
    CoreM RHRed.Rewrite.Renames := do
  let env ← getEnv
  let mut names : RHRed.Rewrite.Renames := {}
  names := names.insert source replacement
  for n in s.order do
    if n == source then continue
    unless s.graph[n]!.deps.any (fun d => names.contains d) do continue
    let old ← proofAt env n
    let body := RHRed.Rewrite.redirect names old.value
    if body == old.value then continue
    let fresh := if n == root then dest else Name.num (Name.str dest "Edit") names.size
    addDecl (.thmDecl { old with name := fresh, value := body, all := [fresh] })
    names := names.insert n fresh
  unless names[root]? == some dest do throwError "Input {source} did not reach {dest}"
  return names

/-- A plan item stores the levels of an embedded proof in the destination
    theorem's universe context. A retained theorem uses its own context. -/
private structure Item where
  src : Name
  levels : Option (List Level)

private def usesOf (v : Expr) : IO (Array (Name × List Level)) := do
  let used ← IO.mkRef (#[] : Array (Name × List Level))
  v.forEach fun e => do
    if let .const n us := e then used.modify (·.push (n, us))
  return ← used.get

/-- Process callers first. A kept statement locks its dependencies.
    A discarded statement has no such charge. The order used by scan has
    every dependency before its callers. No unfolding of definitions. -/
private def makePlan (env : Environment) (s : RHRed.Result) (locked : NameHashSet)
    (root dataInput thickInput : Name) : CoreM (Array Item) := do
  let mods := env.header.moduleNames.map fun m =>
    [`New, `Lib, `RHNative, `RHInterchange, `RHCriterion, `RHRed, `Mathlib,
     `RHRedWeakPNT, `RHRedPrimeRoot, `RHRedPrimeRootDisc, `PrimeRootDecomposition,
     `PrimeSeedAdmissibility, `PrimeSeedPrimality].any (·.isPrefixOf m)
  let mut held := locked
  let mut owner : Std.HashMap Name (Name × List Level) := {}
  let mut mixed : NameHashSet := {}
  let mut weight : Std.HashMap Name Nat := {}
  let mut out : Array Item := #[]
  let mut polyCount : Nat := 0
  let mut protectedCount : Nat := 0
  let mut mass : Nat := 0
  for n in s.order.reverse do
    let row := s.graph[n]!
    let allowed := match env.getModuleIdxFor? n with
      | some idx => mods[idx.toNat]!
      | none => (`RHRedPrimeRootDisc.Compare).isPrefixOf n
    if held.contains n || !allowed then
      for d in row.deps do held := held.insert d
      continue
    let some (.thmInfo th) := env.find? n |
      for d in row.deps do held := held.insert d
      continue
    if n != root && !owner.contains n then continue
    let mut groupName := n
    let mut chosenLevels : Option (List Level) := none
    if n != root && n != dataInput && n != thickInput && !mixed.contains n then
      if let some (g, us) := owner[n]? then
        if us != th.levelParams.map Level.param then
          protectedCount := protectedCount + 1
        else if weight[g]! + row.size ≤ 350000 then
          groupName := g
          chosenLevels := some us
          if !us.isEmpty then polyCount := polyCount + 1
    if chosenLevels.isNone then
      for d in th.type.getUsedConstants do held := held.insert d
    weight := weight.insert groupName ((weight[groupName]?).getD 0 + row.size)
    out := out.push ⟨n, chosenLevels⟩
    mass := mass + row.size
    for (d, us) in (← usesOf th.value) do
      if held.contains d || mixed.contains d then continue
      if let some (g, vs) := owner[d]? then
        if g != groupName || vs != us then mixed := mixed.insert d
      else
        owner := owner.insert d (groupName, us)
  logInfo m!"PrimeRootDisc plan {out.size} theorems, {mass} nodes, {polyCount} polymorphic merges, {protectedCount} level-changing opportunities skipped"
  return out.reverse

private def rewriteBody (names : RHRed.Rewrite.Renames) (embedded : Std.HashMap Name Expr)
    (v : Expr) : Expr :=
  v.replace fun e => match e with
    | .const n us =>
      match names[n]? with
      | some a => some (.const a us)
      | none => embedded[n]?
    | _ => none

/-- Reuse an already kernel-checked part only at the same source theorem
    and with exactly the body produced by this pass. This does not alter
    the plan or reuse a previous root. Carry names, never expression trees,
    between runs. The current pass still counts every reachable part. -/
private def foldProof (items : Array Item) (root dest : Name)
    (previous : RHRed.Rewrite.Renames) : CoreM RHRed.Rewrite.Renames := do
  let env ← getEnv
  let mut names : RHRed.Rewrite.Renames := {}
  let mut embedded : Std.HashMap Name Expr := {}
  let mut reused : Nat := 0
  for item in items do
    let n := item.src
    let old ← proofAt env n
    let body := rewriteBody names embedded old.value
    if item.levels.isSome then
      embedded := embedded.insert n body
      continue
    if n != root && body == old.value then continue
    if n != root then
      if let some prev := previous[n]? then
        let th ← proofAt env prev
        if th.type == old.type && th.value == body then
          names := names.insert n prev
          reused := reused + 1
          continue
    let fresh := if n == root then dest else Name.num (Name.str dest "Part") names.size
    addDecl (.thmDecl { old with name := fresh, value := body, all := [fresh] })
    names := names.insert n fresh
  unless names[root]? == some dest do throwError "Unchanged arithmetic root"
  logInfo m!"PrimeRootDisc embedded {embedded.size} proofs, rebuilt {names.size - reused}, reused {reused}"
  return names

private def criterion : Name := ``RHRed.LargeDescent.criterion
private def radial : Name := ``RHRed.RadialCheck.joint
private def thick : Name := ``RHRed.TransferDescent.denserData

private def reportGraph (label : String) (s : RHRed.Result) : CoreM Unit := do
  logInfo m!"PrimeRootDisc {label}, {s.order.size} declarations, {s.nodes} compound nodes"

/-- Check the exact input after any renaming. A second proof of this type,
    including an anonymized copy of the old supplier, fails the audit. -/
private def audit (env : Environment) (s : RHRed.Result) (root bound : Name)
    (base : TheoremVal) (supplyType : Expr) : CoreM Name := do
  let t ← proofAt env root
  unless t.type == base.type && t.type.isConstOf `RiemannHypothesis do
    throwError "Changed RH target at {root}"
  unless t.value == mkApp (mkConst criterion) (mkConst bound) &&
      s.order.contains bound && s.order.contains criterion do
    throwError "Changed application at {root}"
  let actual ← collectAxioms root
  let expected := #[``propext, ``Classical.choice, ``Quot.sound]
  unless actual.size == expected.size && expected.all (fun a => actual.contains a) do
    throwError "Unexpected axioms {actual} at {root}"
  let mut hits : Array Name := #[]
  for n in s.order do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if n != root && ci.type == base.type then
      throwError "Closed RH input {n} in {root}"
    if ci.type == supplyType then hits := hits.push n
  unless hits.size == 1 do throwError "Unexpected data inputs {hits} at {root}"
  for n in #[`riemannHypothesis, `New.grh, `RHInterchange.directRH, `RHRed.reducedRH,
      `RHRed.combinedRH, `RHRed.windowRH, `RHRed.viaPrimeSquares, `RHRed.AnalyticDescent.bestRH,
      `RHRed.TransferDescent.bestRH, `RHRed.TransferDescent.controlBound,
      `RHRed.ThickTransfer.transfer, thick, ``primeError_eq_sum] do
    if s.order.contains n then throwError "Unexpected input {n} in {root}"
  logInfo m!"PrimeRootDisc {root} supplier {hits[0]!}, axioms {actual}"
  reportGraph s!"root comparison {root}" s
  return hits[0]!

private def reportDelta (label : String) (a b : Nat) : CoreM Unit := do
  if b < a then
    logInfo m!"PrimeRootDisc {label} saved {a - b} compound nodes"
  else
    logInfo m!"PrimeRootDisc {label} added {b - a} compound nodes"

private structure CommonGraph where
  base : TheoremVal
  joint : RHRed.Result
  locked : NameHashSet
  dataType : Expr
  original : Name
  folded : Name
  nodes : Nat

private structure PassResult where
  graph : RHRed.Graph
  parts : RHRed.Rewrite.Renames
  nodes : Nat

/-- Redirect all users of the old data, including the transfer wrapper.
    Reject a second supplier before any proof can be embedded. -/
private def prepareInput (a : CommonGraph) (provider joint : Name) (cache : RHRed.Graph)
    (roots : Bool) : CoreM (RHRed.Result × Name) := do
  let src ← proofAt (← getEnv) provider
  unless src.type == a.dataType do throwError "Wrong data type at {provider}"
  let edit ← replaceInput a.joint radial joint a.original provider
  let some dt := edit[thick]? | throwError "Transfer was not redirected"
  let env ← getEnv
  let fresh ← proofAt env dt
  unless fresh.value == mkApp (mkConst ``RHRed.ThickTransfer.transfer) (mkConst provider) do
    throwError "Wrong transfer input at {dt}"
  let s ← RHRed.scan env joint cache
  unless s.order.contains provider && s.order.contains dt &&
      s.order.contains ``RHRed.Radial.primeError_eq_sum do
    throwError "Missing pre-fold boundary in {joint}"
  for n in s.order do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if ci.type == a.dataType && n != provider && n != dt then
      throwError "Unselected pre-fold supplier {n} at {joint}"
    if ci.type == a.base.type then throwError "Pre-fold RH input {n} at {joint}"
  unless s.order.contains `PrimeSeedAdmissibility.IsPrimeRoot == roots do
    throwError "Unexpected root predicate dependency at {joint}"
  unless s.order.contains `RHRedPrimeRoot.fixed_log_root_window ==
      (provider == ``RHRedPrimeRoot.data_of_uniform) do
    throwError "Unexpected fixed-width dependency at {joint}"
  unless s.order.contains ``RHRedPrimeRootDisc.disc_mass ==
      (provider != ``RHRedPrimeRoot.data_of_uniform) do
    throwError "Unexpected disc dependency at {joint}"
  unless s.order.contains ``RHRedPrimeRootDisc.uniform_prime_root_window ==
      (provider == ``RHRedPrimeRootDisc.data_of_uniform) do
    throwError "Unexpected growing root window at {joint}"
  if s.order.contains ``exists_prime_modEq_one_log_mem then
    throwError "Original prime window retained at {joint}"
  reportGraph s!"before fold {provider}" s
  return (s, dt)

private def compareOne (a : CommonGraph) (priorPass : PassResult) (provider dest : Name)
    (roots : Bool) : CoreM PassResult := do
  let joint := Name.str dest "Joint"
  let full := Name.str dest "Full"
  let bound := Name.str dest "Bound"
  let (s, dt) ← prepareInput a provider joint priorPass.graph roots
  let items ← makePlan (← getEnv) s a.locked joint provider dt
  let parts ← foldProof items joint full priorPass.parts
  let newD := (parts[provider]?).getD provider
  let newDt := (parts[dt]?).getD dt
  let after ← RHRed.scan (← getEnv) full s.graph
  unless after.order.contains newD && after.order.contains newDt do
    throwError "Lost folded boundary at {full}"
  let _ ← replaceInput after full bound newDt newD
  let body := mkApp (mkConst criterion) (mkConst bound)
  let base := a.base
  addDecl (.thmDecl { base with name := dest, value := body, all := [dest] })
  let env ← getEnv
  let closed ← RHRed.scan env dest after.graph
  let selected ← audit env closed dest bound base a.dataType
  unless selected == newD do throwError "Expected {newD}, got {selected}"
  for n in #[a.original, a.folded, ``exists_data, dt, newDt, radial, joint, full,
      ``RHRed.RadialCheck.bound, ``RHRed.RadialCheck.radialRH] do
    if closed.order.contains n then throwError "Displaced input {n} at {dest}"
  let arithmetic ← RHRed.scan env bound closed.graph
  reportGraph s!"folded arithmetic {dest}" arithmetic
  logInfo m!"PrimeRootDisc {provider} became {selected}, extra nodes {closed.nodes - arithmetic.nodes}"
  reportDelta s!"{dest} versus A" a.nodes closed.nodes
  return ⟨arithmetic.graph, parts, closed.nodes⟩

private def compareAll : CoreM Unit := do
  let env ← getEnv
  let base ← proofAt env ``RHRed.RadialCheck.radialRH
  let dataType := (← proofAt env ``exists_data).type
  let ref ← RHRed.scan env base.name (← RHRed.restoredGraph env)
  let folded ← audit env ref base.name ``RHRed.RadialCheck.bound base dataType
  let analytic ← RHRed.scan env criterion ref.graph
  let mut locked : NameHashSet := {}
  for n in analytic.order do locked := locked.insert n
  let factor ← RHRed.scan env ``RHRed.TransferDescent.factorBound analytic.graph
  let d ← findInput env factor ``exists_data
  let joint ← RHRed.scan env radial factor.graph
  unless joint.order.contains d && joint.order.contains thick &&
      joint.order.contains ``RHRed.Radial.primeError_eq_sum do
    throwError "Original radial boundary moved"
  let a : CommonGraph := ⟨base, joint, locked, dataType, d, folded, ref.nodes⟩
  let start : PassResult := ⟨joint.graph, {}, ref.nodes⟩
  let b ← compareOne a start ``RHRedPrimeRoot.data_of_uniform
    `RHRedPrimeRootDisc.Compare.fixedWidthRH true
  let c ← compareOne a b ``RHRedPrimeRootDisc.data_of_uniform
    `RHRedPrimeRootDisc.Compare.discRH true
  let d ← compareOne a c ``RHRedPrimeRootDisc.data_of_ordinary
    `RHRedPrimeRootDisc.Compare.ordinaryRH false
  reportDelta "C versus B" b.nodes c.nodes
  reportDelta "C versus D" d.nodes c.nodes
  logInfo m!"PrimeRootDisc compound nodes A={a.nodes} B={b.nodes} C={c.nodes} D={d.nodes}"

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM compareAll

example : _root_.RiemannHypothesis := RHRedPrimeRootDisc.Compare.fixedWidthRH
example : _root_.RiemannHypothesis := RHRedPrimeRootDisc.Compare.discRH
example : _root_.RiemannHypothesis := RHRedPrimeRootDisc.Compare.ordinaryRH

end RHRedPrimeRootDisc.Compare
