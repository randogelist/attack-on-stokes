import RHRed.Combined

/-!
Fuse proofs across the closed graph of RHRed.combinedRH. The two sides
of FixedPrimeBound are kept separate, including all their shared dependencies.
Use the same compound-node count as RHRed.Reduce and RHRed.AnalyticDescent.
All new theorem bodies are checked by Lean. No definition is changed.
-/

namespace RHRed.LargeDescent
open Lean

private structure Entry where
  size : Nat
  deps : Array Name
  deriving Inhabited

private abbrev Graph := Std.HashMap Name Entry

/-- Count structurally distinct compound nodes within a declaration. Include
    its statement, proof or definition, and the owners of projections. -/
private def inspectDecl (ci : ConstantInfo) : IO Entry := do
  let size ← IO.mkRef (0 : Nat)
  let deps ← IO.mkRef ({} : Std.HashSet Name)
  let root := match ci.value? (allowOpaque := true) with
    | some v => mkApp ci.type v
    | none => ci.type
  root.forEach fun e => do
    match e with
    | .const n _ => deps.modify (·.insert n)
    | .proj n _ _ =>
      deps.modify (·.insert n)
      size.modify (· + 1)
    | .app .. | .letE .. | .lam .. | .forallE .. => size.modify (· + 1)
    | _ => pure ()
  -- The artificial application joins the type and body for one traversal.
  return ⟨(← size.get) - (if (ci.value? (allowOpaque := true)).isSome then 1 else 0),
    (← deps.get).toArray⟩

private structure Result where
  graph : Graph
  nodes : Nat
  order : Array Name

/-- Iterative DFS with postorder for bottom-up theorem replacement. -/
private def scan (env : Environment) (root : Name) (cache : Graph) : IO Result := do
  let mut graph := cache
  let mut reached : NameHashSet := {}
  let mut count := 0
  let mut order := #[]
  let mut todo := #[(root, false)]
  while !todo.isEmpty do
    let (n, done) := todo.back!
    todo := todo.pop
    if done then
      order := order.push n
      continue
    if reached.contains n then continue
    reached := reached.insert n
    let recd ← match graph[n]? with
      | some r => pure r
      | none => do
        let some ci := env.find? n | throw (IO.userError s!"Missing declaration {n}")
        inspectDecl ci
    if !graph.contains n then graph := graph.insert n recd
    count := count + recd.size
    todo := todo.push (n, true)
    for d in recd.deps do
      if !reached.contains d then todo := todo.push (d, false)
  return ⟨graph, count, order⟩

private def checkAxioms (root : Name) : CoreM Unit := do
  let axs ← collectAxioms root
  for a in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Unexpected axiom {a} in {root}"
  logInfo m!"{root} axioms {axs}"

private def reportSize (label : String) (s : Result) : CoreM Unit := do
  let estimate : Nat := (62 * s.nodes + 50) / 100
  logInfo m!"RHRed {label}, {s.order.size} declarations, {s.nodes} compound nodes, {estimate} estimated ERC"

/-- Keep everything shared between the two sides. Freeze the complete
    closure of statements and declarations we will not change. Give
    library theorems a separate work budget, in original compound nodes. -/
private def candidates (env : Environment) (s : Result) (overlapSet : NameHashSet) :
    NameHashSet := Id.run do
  let mods := env.header.moduleNames.map fun m =>
    [`New, `Lib, `RHNative, `RHInterchange, `RHCriterion, `RHRed].any (·.isPrefixOf m)
  let mut keptNames := overlapSet
  let mut todo : Array Name := #[]
  let mut eligible : Array Name := #[]
  let mut libNodes : Nat := 0
  for n in s.order.reverse do
    let row := s.graph[n]!
    if !keptNames.contains n then
      if let some idx := env.getModuleIdxFor? n then
        let isProject := mods[idx.toNat]!
        let isLibrary := (`Mathlib).isPrefixOf env.header.moduleNames[idx.toNat]!
        if isProject || (isLibrary && libNodes + row.size ≤ 8000000) then
          if let some (.thmInfo th) := env.find? n then
            if !isProject then libNodes := libNodes + row.size
            eligible := eligible.push n
            for d in th.type.getUsedConstants do
              keptNames := keptNames.insert d
              todo := todo.push d
            continue
    todo := todo.push n
    for d in row.deps do keptNames := keptNames.insert d
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some row := s.graph[n]? then
      for d in row.deps do
        if !seen.contains d then todo := todo.push d
  let mut movable : NameHashSet := {}
  for n in eligible do
    if !seen.contains n then movable := movable.insert n
  return movable

/-- A proof joins its callers only when all of them already have the
    same destination. This also handles a child with multiple callers
    inside one group. Only monomorphic theorems may lose their names. -/
private def plan (env : Environment) (s : Result) (movable : NameHashSet)
    (root : Name) : NameHashSet := Id.run do
  let mut owner : Std.HashMap Name Name := {}
  let mut mixed : NameHashSet := {}
  let mut weight : Std.HashMap Name Nat := {}
  let mut embedded : NameHashSet := {}
  for n in s.order.reverse do
    unless movable.contains n do continue
    let some (.thmInfo th) := env.find? n | continue
    let row := s.graph[n]!
    let mut bundleId := n
    if n != root && th.levelParams.isEmpty && !mixed.contains n then
      if let some g := owner[n]? then
        if weight[g]! + row.size ≤ 180000 then
          bundleId := g
          embedded := embedded.insert n
    let total := (weight[bundleId]?).getD 0 + row.size
    weight := weight.insert bundleId total
    for d in row.deps do
      unless movable.contains d do continue
      if let some prev := owner[d]? then
        if prev != bundleId then mixed := mixed.insert d
      else
        owner := owner.insert d bundleId
  return embedded

/-- Substitute already rebuilt terms. Each substituted proof is closed.
    Ordinary renamed constants keep all their universe instances. -/
private def redirect (names : Std.HashMap Name Name) (bodies : Std.HashMap Name Expr)
    (body : Expr) : Expr :=
  body.replace fun e => match e with
    | .const n us =>
      match names[n]? with
      | some dest => some (.const dest us)
      | none => if us.isEmpty then bodies[n]? else none
    | _ => none

private def rebuild (s : Result) (overlapSet : NameHashSet) (root dest : Name) :
    CoreM NameHashSet := do
  let env ← getEnv
  let movable := candidates env s overlapSet
  unless movable.contains root do throwError "Fixed root {root}"
  let embedded := plan env s movable root
  let mut names : Std.HashMap Name Name := {}
  let mut bodies : Std.HashMap Name Expr := {}
  let mut changed : Nat := 0
  let mut folded : Nat := 0
  let mut considered : Nat := 0
  let mut workMass : Nat := 0
  for n in s.order do
    unless movable.contains n do continue
    considered := considered + 1
    workMass := workMass + s.graph[n]!.size
    let some (.thmInfo old) := env.find? n | throwError "Expected theorem {n}"
    let body := redirect names bodies old.value
    if embedded.contains n then
      bodies := bodies.insert n body
      folded := folded + 1
      continue
    if n != root && body == old.value then continue
    let fresh := if n == root then dest else Name.num (Name.str dest "Part") changed
    addDecl (.thmDecl { old with name := fresh, value := body, all := [fresh] })
    names := names.insert n fresh
    changed := changed + 1
  unless names[root]? == some dest do throwError "Missed root {root}"
  logInfo m!"LargeDescent {dest}, eligible {considered} ({workMass} nodes), folded {folded}, rebuilt {changed}"
  return embedded

private def assemble (base : TheoremVal) (primeProvider criterion dest : Name)
    (cache : Graph) : CoreM Result := do
  let body := mkApp (mkConst criterion) (mkConst primeProvider)
  addDecl (.thmDecl { base with name := dest, value := body, all := [dest] })
  let env ← getEnv
  let some (.thmInfo t) := env.find? dest | throwError "Missing result {dest}"
  unless t.type == base.type do throwError "Changed statement at {dest}"
  checkAxioms dest
  let allowed ← collectAxioms base.name
  let actual ← collectAxioms dest
  unless actual.size == allowed.size && actual.all (fun a => allowed.contains a) do
    throwError "Axiom mismatch at {dest}"
  let s ← scan env dest cache
  unless s.order.contains primeProvider && s.order.contains criterion do
    throwError "Incomplete assembly at {dest}"
  for n in s.order do
    if n == base.name || n == `RHInterchange.directRH || n == `RHRed.reducedRH ||
        n == `RHRed.windowRH || n == `riemannHypothesis || n == `New.grh ||
        n == `RHRed.viaPrimeSquares || n == `RHRed.AnalyticDescent.bestRH then
      throwError "Unexpected dependency {n}"
  reportSize s!"large {dest}" s
  return s

private def runComparison : CoreM Unit := do
  let env ← getEnv
  let root := ``RHRed.combinedRH
  let p := ``RHRed.finalBound
  let c := ``RHRed.finalCriterion
  let some (.thmInfo base) := env.find? root | throwError "Missing combined theorem"
  unless base.type.isConstOf `RiemannHypothesis do throwError "Wrong closed theorem"
  checkAxioms root
  let initial ← scan env root {}
  let arithmetic ← scan env p initial.graph
  let analytic ← scan env c initial.graph
  unless initial.order.contains p && initial.order.contains c &&
      !arithmetic.order.contains c && !analytic.order.contains p do
    throwError "Expected independent arithmetic and analytic arguments"
  reportSize "large reference" initial
  reportSize "large reference arithmetic" arithmetic
  logInfo m!"LargeDescent original extra {initial.nodes - arithmetic.nodes}"
  let mut seen : NameHashSet := {}
  for n in analytic.order do seen := seen.insert n
  let mut overlapSet : NameHashSet := {}
  let mut overlapNodes : Nat := 0
  for n in arithmetic.order do
    if seen.contains n then
      overlapSet := overlapSet.insert n
      overlapNodes := overlapNodes + initial.graph[n]!.size
  logInfo m!"LargeDescent frozen overlap {overlapNodes}"
  let newC := `RHRed.LargeDescent.criterion
  let newP := `RHRed.LargeDescent.primeProvider
  let foldedC ← rebuild analytic overlapSet c newC
  let a ← assemble base p newC `RHRed.LargeDescent.analyticRH initial.graph
  let foldedP ← rebuild arithmetic overlapSet p newP
  let b ← assemble base newP c `RHRed.LargeDescent.arithmeticRH a.graph
  let both ← assemble base newP newC `RHRed.LargeDescent.bothRH b.graph
  for n in both.order do
    if n == p || n == c || foldedC.contains n || foldedP.contains n then
      throwError "Unexpected retained declaration {n}"
  let afterP ← scan (← getEnv) newP both.graph
  let afterC ← scan (← getEnv) newC both.graph
  unless !afterP.order.contains newC && !afterC.order.contains newP do
    throwError "Lost independent boundary"
  reportSize "large final arithmetic" afterP
  reportSize "large final analytic alone" afterC
  logInfo m!"LargeDescent final extra {both.nodes - afterP.nodes}"
  unless a.nodes ≤ initial.nodes && b.nodes ≤ initial.nodes &&
      both.nodes < initial.nodes && both.nodes ≤ a.nodes && both.nodes ≤ b.nodes do
    throwError "No strict full-graph reduction over the combined theorem"
  unless both.nodes + initial.nodes == a.nodes + b.nodes do
    throwError "Savings did not add across the frozen intersection"
  let saved := initial.nodes - both.nodes
  logInfo m!"LargeDescent analytic saved {initial.nodes - a.nodes}, arithmetic saved {initial.nodes - b.nodes}"
  logInfo m!"LargeDescent total saved {saved} compound nodes, approximately {(62 * saved + 50) / 100} ERC"

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM runComparison

example : RHInterchange.FixedPrimeBound := RHRed.LargeDescent.primeProvider
example : RHInterchange.FixedPrimeBound → _root_.RiemannHypothesis := RHRed.LargeDescent.criterion
example : _root_.RiemannHypothesis := RHRed.LargeDescent.bothRH
#print axioms RHRed.LargeDescent.bothRH

end RHRed.LargeDescent
