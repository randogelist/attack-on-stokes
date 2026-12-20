import RHRed.LargeDescent
import RHRed.FactorialStep
import RHRed.ThickTransfer

/-!
Compare two arithmetic changes in the closed RH graph. Keep the checked
analytic criterion fixed. Count the cost of the denser auxiliary set again
after folding, so that a stronger intermediate result cannot hide a cost.

The second pass allows arbitrary Mathlib theorems with one destination and
one unchanged universe instance. This preserves existing global expression
sharing even outside the merged declarations. All retained types and definitions are
unchanged. Lean checks each new theorem and all closed comparisons.
-/

namespace RHRed.TransferDescent
open Lean

private def proofAt (env : Environment) (n : Name) : CoreM TheoremVal := do
  let some (.thmInfo th) := env.find? n | throwError "Missing theorem {n}"
  return th

/-- Batches rename the two original theorems. Recover them by their exact
    statement in the pre-fold arithmetic graph. -/
private def findInput (env : Environment) (s : Result) (orig : Name) : CoreM Name := do
  let th ← proofAt env orig
  let mut hits : Array Name := #[]
  for n in s.order do
    if let some (.thmInfo a) := env.find? n then
      if a.type == th.type then hits := hits.push n
  unless hits.size == 1 do throwError "Expected one input for {orig}, got {hits}"
  logInfo m!"TransferDescent input {orig} at {hits[0]!}"
  return hits[0]!

private def replaceInput (s : Result) (root dest source replacement : Name) : CoreM Unit := do
  let env ← getEnv
  let mut names : Rewrite.Renames := {}
  names := names.insert source replacement
  for n in s.order do
    if n == source then continue
    unless s.graph[n]!.deps.any (fun d => names.contains d) do continue
    let old ← proofAt env n
    let body := Rewrite.redirect names old.value
    if body == old.value then continue
    let fresh := if n == root then dest else Name.num (Name.str dest "Edit") names.size
    addDecl (.thmDecl { old with name := fresh, value := body, all := [fresh] })
    names := names.insert n fresh
  unless names[root]? == some dest do throwError "Input {source} did not reach {dest}"

/-- All measured applications have the original closed type and axiom set. -/
private def measureClosed (base : TheoremVal) (p c dest : Name) (cache : Graph) : CoreM Result := do
  let application := mkApp (mkConst c) (mkConst p)
  addDecl (.thmDecl { base with name := dest, value := application, all := [dest] })
  let env ← getEnv
  let t ← proofAt env dest
  unless t.type == base.type do throwError "Changed conclusion"
  checkAxioms dest
  let allowed ← collectAxioms base.name
  let actual ← collectAxioms dest
  unless actual.size == allowed.size && actual.all (fun a => allowed.contains a) do
    throwError "Axiom mismatch"
  let s ← scan env dest cache
  unless s.order.contains p && s.order.contains c do throwError "Missing proof boundary"
  for n in #[base.name, `RHInterchange.directRH, `RHRed.reducedRH, `RHRed.combinedRH,
      `RHRed.windowRH, `riemannHypothesis, `New.grh, `RHRed.viaPrimeSquares,
      `RHRed.AnalyticDescent.bestRH] do
    if s.order.contains n then throwError "Unexpected upstream root {n}"
  reportSize s!"transfer {dest}" s
  return s

private def reportDelta (label : String) (a b : Result) : CoreM Unit := do
  if b.nodes < a.nodes then
    logInfo m!"TransferDescent {label} saved {a.nodes - b.nodes} nodes"
  else
    logInfo m!"TransferDescent {label} added {b.nodes - a.nodes} nodes"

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
private def makePlan (env : Environment) (s : Result) (locked : NameHashSet)
    (root dataInput thickInput : Name) : CoreM (Array Item) := do
  let mods := env.header.moduleNames.map fun m =>
    [`New, `Lib, `RHNative, `RHInterchange, `RHCriterion, `RHRed, `Mathlib].any (·.isPrefixOf m)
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
      | none => (`RHRed.TransferDescent).isPrefixOf n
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
  logInfo m!"TransferDescent plan {out.size} theorems, {mass} nodes, {polyCount} polymorphic merges, {protectedCount} level-changing opportunities skipped"
  return out.reverse

private def rewriteBody (names : Rewrite.Renames) (embedded : Std.HashMap Name Expr)
    (v : Expr) : Expr :=
  v.replace fun e => match e with
    | .const n us =>
      match names[n]? with
      | some a => some (.const a us)
      | none => embedded[n]?
    | _ => none

private def foldProof (items : Array Item) (root dest : Name) : CoreM Rewrite.Renames := do
  let env ← getEnv
  let mut names : Rewrite.Renames := {}
  let mut embedded : Std.HashMap Name Expr := {}
  for item in items do
    let n := item.src
    let old ← proofAt env n
    let body := rewriteBody names embedded old.value
    if item.levels.isSome then
      embedded := embedded.insert n body
      continue
    if n != root && body == old.value then continue
    let fresh := if n == root then dest else Name.num (Name.str dest "Part") names.size
    addDecl (.thmDecl { old with name := fresh, value := body, all := [fresh] })
    names := names.insert n fresh
  unless names[root]? == some dest do throwError "Unchanged arithmetic root"
  logInfo m!"TransferDescent embedded {embedded.size} proofs, rebuilt {names.size}"
  return names

private def runTransfer : CoreM Unit := do
  let env ← getEnv
  let base ← proofAt env ``RHRed.LargeDescent.bothRH
  unless base.type.isConstOf `RiemannHypothesis do throwError "Wrong reference"
  checkAxioms base.name
  let p := ``RHRed.finalBound
  let c := ``RHRed.LargeDescent.criterion
  let reference ← scan env base.name (← restoredGraph env)
  reportSize "transfer reference" reference
  unless reference.nodes == 141270855 do throwError "Reference changed"
  let analytic ← scan env c reference.graph
  let initial ← scan env p analytic.graph
  let h ← findInput env initial ``Data.heightPerRow_le
  let d ← findInput env initial ``exists_data
  let ht := ``RHRed.FactorialStep.heightPerRow_le
  let dt := `RHRed.TransferDescent.denserData
  let src ← proofAt env d
  let body := mkApp (mkConst ``RHRed.ThickTransfer.transfer) (mkConst d)
  addDecl (.thmDecl { src with name := dt, value := body, all := [dt] })
  let raw ← measureClosed base p c `RHRed.TransferDescent.startRH initial.graph
  let pf := `RHRed.TransferDescent.factorBound
  replaceInput initial p pf h ht
  let factor ← measureClosed base pf c `RHRed.TransferDescent.factorRH raw.graph
  unless factor.order.contains ht && !factor.order.contains h do throwError "Height exchange failed"
  reportDelta "factorial before folding" raw factor
  let pfGraph ← scan (← getEnv) pf factor.graph
  let pt := `RHRed.TransferDescent.jointBound
  replaceInput pfGraph pf pt d dt
  let joint ← measureClosed base pt c `RHRed.TransferDescent.jointRH pfGraph.graph
  unless joint.order.contains dt && joint.order.contains ht &&
      joint.order.contains ``RHRed.ThickTransfer.transfer && joint.order.contains d do
    throwError "Missing mathematical input"
  reportDelta "thickness before folding" factor joint
  let env ← getEnv
  let arithmetic ← scan env pt joint.graph
  let mut locked : NameHashSet := {}
  for n in analytic.order do locked := locked.insert n
  let items ← makePlan env arithmetic locked pt d dt
  let full := `RHRed.TransferDescent.fullBound
  let renamed ← foldProof items pt full
  let newD := (renamed[d]?).getD d
  let newDt := (renamed[dt]?).getD dt
  let both ← measureClosed base full c `RHRed.TransferDescent.bothRH arithmetic.graph
  let after ← scan (← getEnv) full both.graph
  unless after.order.contains newDt && after.order.contains newD && !after.order.contains h &&
      !after.order.contains c && !analytic.order.contains full do
    throwError "Lost folded boundary"
  let mut folded : NameHashSet := {}
  for item in items do
    if item.levels.isSome then folded := folded.insert item.src
  for n in both.order do
    if folded.contains n then throwError "Still reachable after embedding {n}"
  reportSize "transfer folded arithmetic" after
  reportDelta "wider pass vs joint" joint both
  reportDelta "both vs LargeDescent" reference both
  -- Paired control: remove just the transfer, using the very same folded
  -- supplier. This does not rebuild or select a different library plan.
  let control := `RHRed.TransferDescent.controlBound
  replaceInput after full control newDt newD
  let single ← measureClosed base control c `RHRed.TransferDescent.controlRH after.graph
  unless !single.order.contains newDt && single.order.contains newD do
    throwError "Failed to isolate the transfer cost"
  reportDelta "thickness after folding" single both
  reportDelta "factorial plus wider pass vs LargeDescent" reference single
  let chosen := if both.nodes ≤ single.nodes then full else control
  let best ← measureClosed base chosen c `RHRed.TransferDescent.bestRH single.graph
  unless best.nodes == min both.nodes single.nodes do throwError "Selection cost changed"
  unless best.nodes < reference.nodes do throwError "No improvement over LargeDescent"
  let bestP ← scan (← getEnv) chosen best.graph
  let saved := reference.nodes - best.nodes
  reportSize "transfer best arithmetic" bestP
  logInfo m!"TransferDescent winner {chosen}, extra {best.nodes - bestP.nodes}, saved {saved} compound nodes, approximately {(62 * saved + 50) / 100} ERC"

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM runTransfer

example : RHInterchange.FixedPrimeBound := RHRed.TransferDescent.fullBound
example : RHInterchange.FixedPrimeBound := RHRed.TransferDescent.controlBound
example : _root_.RiemannHypothesis := RHRed.TransferDescent.bothRH
example : _root_.RiemannHypothesis := RHRed.TransferDescent.bestRH
#print axioms RHRed.TransferDescent.bothRH
#print axioms RHRed.TransferDescent.bestRH

end RHRed.TransferDescent
