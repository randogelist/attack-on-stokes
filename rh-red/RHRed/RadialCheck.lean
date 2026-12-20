import RHRed.TransferDescent
import RHRed.Radial

/-!
# Closed RH comparison for the radial prime-error formula

Use the arithmetic input to TransferDescent before folding, change only
the finite shell identity, and replay the same folding and control step.
Keep its analytic criterion in both complete proofs. The private helpers
below follow RHRed.TransferDescent at dea46fa8ae53, with this module's
namespace eligible for folding as well. This keeps the original build
and its private routines untouched.
-/

namespace RHRed.RadialCheck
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
  logInfo m!"RadialCheck input {orig} at {hits[0]!}"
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
  reportSize s!"radial {dest}" s
  return s

private def reportDelta (label : String) (a b : Result) : CoreM Unit := do
  if b.nodes < a.nodes then
    logInfo m!"RadialCheck {label} saved {a.nodes - b.nodes} nodes"
  else
    logInfo m!"RadialCheck {label} added {b.nodes - a.nodes} nodes"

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
      | none => (`RHRed.RadialCheck).isPrefixOf n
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
  logInfo m!"RadialCheck plan {out.size} theorems, {mass} nodes, {polyCount} polymorphic merges, {protectedCount} level-changing opportunities skipped"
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
  logInfo m!"RadialCheck embedded {embedded.size} proofs, rebuilt {names.size}"
  return names

private def runRadial : CoreM Unit := do
  let env ← getEnv
  let base ← proofAt env ``RHRed.TransferDescent.bestRH
  unless base.type.isConstOf `RiemannHypothesis do throwError "Changed RH target"
  checkAxioms base.name
  let ref ← scan env base.name (← restoredGraph env)
  reportSize "radial reference" ref
  let c := ``RHRed.LargeDescent.criterion
  let control := ``RHRed.TransferDescent.controlBound
  unless ref.order.contains control && ref.order.contains c do
    throwError "TransferDescent no longer uses the expected control and criterion"
  let analytic ← scan env c ref.graph
  let factor ← scan env ``RHRed.TransferDescent.factorBound analytic.graph
  let d ← findInput env factor ``exists_data
  let dt := ``RHRed.TransferDescent.denserData
  let p := ``RHRed.TransferDescent.jointBound
  let original ← scan env p factor.graph
  let src ← findInput env original ``primeError_eq_sum
  let dest := ``RHRed.Radial.primeError_eq_sum
  let th ← proofAt env src
  let check := `RHRed.RadialCheck.sameInput
  addDecl (.thmDecl { th with name := check, value := mkConst dest, all := [check] })
  let radial := `RHRed.RadialCheck.joint
  replaceInput original p radial src dest
  let env ← getEnv
  let candidate ← scan env radial original.graph
  unless candidate.order.contains dest && !candidate.order.contains src &&
      !candidate.order.contains ``primeError_eq_sum do
    throwError "Radial replacement failed to displace the prior proof"
  reportDelta "arithmetic before folding" original candidate
  let mut locked : NameHashSet := {}
  for n in analytic.order do locked := locked.insert n
  let items ← makePlan env candidate locked radial d dt
  let full := `RHRed.RadialCheck.full
  let renamed ← foldProof items radial full
  let after ← scan (← getEnv) full candidate.graph
  let newD := (renamed[d]?).getD d
  let newDt := (renamed[dt]?).getD dt
  let bound := `RHRed.RadialCheck.bound
  replaceInput after full bound newDt newD
  let test ← measureClosed base bound c `RHRed.RadialCheck.radialRH after.graph
  unless test.order.contains newD && !test.order.contains newDt &&
      !test.order.contains control && !test.order.contains src &&
      !test.order.contains ``primeError_eq_sum do
    throwError "Unexpected retained supplier"
  let arith ← scan (← getEnv) bound test.graph
  reportSize "radial arithmetic" arith
  let mut old : NameHashSet := {}
  for n in ref.order do old := old.insert n
  let mut shared : Nat := 0
  for n in test.order do
    if old.contains n then shared := shared + test.graph[n]!.size
  logInfo m!"RadialCheck shared {shared}, removed {ref.nodes - shared}, added {test.nodes - shared}, extra beyond arithmetic {test.nodes - arith.nodes}"
  reportDelta "complete graph" ref test
  if test.nodes < ref.nodes then
    logInfo m!"RadialCheck smaller by an estimated {(62 * (ref.nodes - test.nodes) + 50) / 100} ERC"
  else
    logInfo m!"RadialCheck retain {base.name}"

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM runRadial

example : RHInterchange.FixedPrimeBound := RHRed.RadialCheck.bound
example : _root_.RiemannHypothesis := RHRed.RadialCheck.radialRH
#print axioms RHRed.Radial.primeError_eq_sum
#print axioms RHRed.RadialCheck.radialRH

end RHRed.RadialCheck
