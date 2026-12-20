import RHRed.FitCheck
import RHRed.TransferDescent

/-!
Downstream comparison only. Adapted from RHRed.TransferDescent at
5b3a6d84116506b8e7f163c04f74535430deff70. Keep the same analytic criterion
and the 350000-node cap. No thick-transfer wrapper is introduced, so no
data inputs need temporary protection. Apply exactly the same fold to
the unmodified projected provider and to each arithmetic substitution.
-/

namespace RHRed.ClosedTrials
open Lean

/-- A direct type check independent of all metaprogramming below. -/
theorem joined : _root_.RiemannHypothesis :=
  RHRed.LargeDescent.criterion RHRed.projectedBound

#print axioms RHRed.ClosedTrials.joined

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
  logInfo m!"ClosedTrials input {orig} at {hits[0]!}"
  return hits[0]!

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
      `RHRed.AnalyticDescent.bestRH, `RHRed.LargeDescent.bothRH,
      `RHRed.projectionRH, `RHRed.projectedRH, `RHRed.TransferDescent.controlRH,
      `RHRed.TransferDescent.bothRH, `RHRed.TransferDescent.controlBound,
      `LinearMap.finrank_maxGenEigenspace_eq, `card_hom_lattice_eq_card_equivariant] do
    if s.order.contains n then throwError "Unexpected upstream root {n}"
  reportSize s!"closed trial {dest}" s
  return s

private def reportDelta (label : String) (a b : Result) : CoreM Unit := do
  if b.nodes < a.nodes then
    logInfo m!"ClosedTrials {label} saved {a.nodes - b.nodes} nodes"
  else
    logInfo m!"ClosedTrials {label} added {b.nodes - a.nodes} nodes"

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
    (root : Name) : CoreM (Array Item) := do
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
      | none => (`RHRed.ClosedTrials).isPrefixOf n
    if held.contains n || !allowed then
      for d in row.deps do held := held.insert d
      continue
    let some (.thmInfo th) := env.find? n |
      for d in row.deps do held := held.insert d
      continue
    if n != root && !owner.contains n then continue
    let mut groupName := n
    let mut chosenLevels : Option (List Level) := none
    if n != root && !mixed.contains n then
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
  logInfo m!"ClosedTrials plan {out.size} theorems, {mass} nodes, {polyCount} polymorphic merges, {protectedCount} level-changing opportunities skipped"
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
  logInfo m!"ClosedTrials embedded {embedded.size} proofs, rebuilt {names.size}"
  return names

/-- Stage each input once and redirect all affected callers in dependency order. -/
private def stage (s : Result) (root tag : Name) (changes : Array (Name × Name)) :
    CoreM (Name × Array Name) := do
  if changes.isEmpty then return (root, #[])
  let env ← getEnv
  let mut names : Rewrite.Renames := {}
  let mut banned : Array Name := #[]
  for (orig, dest) in changes do
    let src ← findInput env s orig
    if names.contains src || src == dest then throwError "Redundant edit {src}"
    let th ← proofAt env src
    let witness := Name.num (Name.str tag "InputCheck") names.size
    let body := mkConst dest (th.levelParams.map Level.param)
    addDecl (.thmDecl { th with name := witness, value := body, all := [witness] })
    names := names.insert src dest
    banned := (banned.push src).push orig
  for n in s.order do
    if names.contains n then continue
    unless s.graph[n]!.deps.any (fun d => names.contains d) do continue
    let th ← proofAt env n
    let body := Rewrite.redirect names th.value
    if body == th.value then continue
    let dest := Name.num (Name.str tag "Edit") names.size
    addDecl (.thmDecl { th with name := dest, value := body, all := [dest] })
    names := names.insert n dest
  let some root' := names[root]? | throwError "No change reached {root}"
  return (root', banned)

/-- A score is for the closed application, including the full cost of
    constructing its arithmetic input. No trial depends on any other score. -/
def runTrial (tag : Name) (changes : Array (Name × Name)) (previous : Name) : CoreM Unit := do
  let env ← getEnv
  let base ← proofAt env ``RHRed.TransferDescent.bestRH
  unless base.type.isConstOf `RiemannHypothesis do throwError "Baseline type changed"
  checkAxioms base.name
  let ref ← scan env base.name (← restoredGraph env)
  let c := ``RHRed.LargeDescent.criterion
  unless ref.order.contains c do throwError "Incompatible analytic criterion"
  reportSize "incumbent" ref
  let prev ← scan env previous ref.graph
  reportSize s!"preceding trial {previous}" prev
  let analytic ← scan env c prev.graph
  let p := ``RHRed.projectedBound
  let source ← scan env p analytic.graph
  let (staged, banned) ← stage source p tag changes
  let arith ← scan (← getEnv) staged source.graph
  for (_, dest) in changes do
    unless arith.order.contains dest do throwError "Unused replacement {dest}"
  let mut excluded : NameHashSet := {}
  excluded := excluded.insert previous
  for n in banned do
    excluded := excluded.insert n
    if arith.order.contains n then throwError "Input still present: {n}"
  if changes.any (fun pair => pair.1 == `Data.remainder_eq) then
    let oldWeight ← findInput env source ``primeError_eq_sum
    excluded := (excluded.insert oldWeight).insert `primeError_eq_sum
    unless arith.order.contains `RHRed.Radial.primeError_eq_sum &&
        !arith.order.contains oldWeight && !arith.order.contains `primeError_eq_sum do
      throwError "The orbit proof must also displace the old radial identity"
  reportSize s!"{tag} arithmetic before folding" arith
  let mut locked : NameHashSet := {}
  for n in analytic.order do locked := locked.insert n
  let items ← makePlan (← getEnv) arith locked staged
  let bound := Name.str tag "bound"
  let _ ← foldProof items staged bound
  let out := Name.str tag "closedRH"
  let r ← measureClosed base bound c out arith.graph
  for item in items do
    if item.levels.isSome then excluded := excluded.insert item.src
  for n in r.order do
    if n == p || n == staged || excluded.contains n then
      throwError "Displaced name is still reachable: {n}"
  let provider ← scan (← getEnv) bound r.graph
  if provider.order.contains c then throwError "Criterion in arithmetic"
  reportSize s!"{tag} folded arithmetic" provider
  reportDelta s!"{tag} vs preceding trial" prev r
  reportDelta s!"{tag} vs incumbent" ref r

end RHRed.ClosedTrials
