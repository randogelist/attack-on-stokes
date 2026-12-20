import RHRed.Batched

/-!
Repeated comparisons above the arithmetic proof of FixedPrimeBound.

Start with the already rewritten, closed theorem from RHRed.Batched. Keep the
actual arithmetic argument and its entire dependency graph. A round expands
proofs used only by the current root and may specialize their head applications.
This is proof-term reduction. It does not improve the prime-error exponent.

The measurement functions are local copies from RHRed.Reduce so that this
experiment can reuse the existing eight checkpoints without changing the tools.
-/

namespace RHRed.AnalyticDescent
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

private partial def bare : Expr → Expr
  | .mdata _ e => bare e
  | e => e

/-- Identify the arithmetic argument in the rebuilt theorem, even if its name
changed during the eight rewrites. Its entire closure is held fixed. -/
private def splitClosedRoot (env : Environment) (t : TheoremVal) : CoreM (Name × Name) := do
  let .app fn arg := bare t.value | throwError "Expected the closed application"
  let .const f _ := bare fn | throwError "Expected a named analytic implication"
  let .const p _ := bare arg | throwError "Expected a named arithmetic proof"
  let some (.thmInfo a) := env.find? f | throwError "Missing analytic theorem {f}"
  let some (.thmInfo b) := env.find? p | throwError "Missing arithmetic theorem {p}"
  let .forallE _ dom cod _ := a.type | throwError "Expected an implication"
  unless b.type.isConstOf `RHInterchange.FixedPrimeBound &&
      dom == b.type && cod == t.type do
    throwError "The FixedPrimeBound boundary changed"
  return (f, p)

/-- Only direct, non-polymorphic, project theorem dependencies with no
other reachable parent are eligible. Count incoming edges from statements
as well as proofs. Neither an arithmetic dependency nor a definition is
ever expanded. -/
private def pickFrontier (env : Environment) (s : Result) (root : Name) (frozenSet : NameHashSet) :
    CoreM (Array (Name × Expr)) := do
  let mut blocked : NameHashSet := {}
  for n in s.order do
    if n == root || frozenSet.contains n then continue
    for d in s.graph[n]!.deps do
      blocked := blocked.insert d
  let mut out : Array (Name × Expr) := #[]
  for n in s.graph[root]!.deps do
    if blocked.contains n || frozenSet.contains n then continue
    let some (.thmInfo th) := env.find? n | continue
    if !th.levelParams.isEmpty then continue
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless [`New, `Lib, `RHInterchange, `RHCriterion, `RHNative, `RHRed].any
      (fun p => p.isPrefixOf modName) do continue
    out := out.push (n, th.value)
  return out

private def expandProofs (xs : Array (Name × Expr)) (body : Expr) : Expr :=
  let subs := xs.foldl (fun (m : Std.HashMap Name Expr) p => m.insert p.1 p.2) {}
  body.replace fun e => match e with
    | .const n [] => subs[n]?
    | _ => none

/-- Specialize an actual lambda only at the outer application. -/
private def betaHeadOnce (e : Expr) : Expr :=
  match bare e with
  | .app fn arg =>
    match bare fn with
    | .lam _ _ body _ => body.instantiate1 arg
    | _ => e
  | _ => e

private def reportSplit (label : String) (s arithmetic : Result) : CoreM Unit := do
  reportSize label s
  logInfo m!"RHRed {label}, analytic and join only {s.nodes - arithmetic.nodes} compound nodes"

/-- Reuse an old theorem only as a type template. Each trial is checked
by the kernel before any score can be accepted. -/
private def runDescent (start : Name) (rounds : Nat) : CoreM Unit := do
  let env ← getEnv
  let some (.thmInfo base) := env.find? start | throwError "Missing {start}"
  unless base.type.isConstOf `RiemannHypothesis do
    throwError "Expected the exact closed Mathlib RH statement"
  checkAxioms start
  let expected ← collectAxioms start
  let (bridge, provider) ← splitClosedRoot env base
  logInfo m!"RHRed frozen arithmetic {provider}, analytic implication {bridge}"
  let initial ← scan env start {}
  let arithRun ← scan env provider initial.graph
  -- Use reachability, not all entries in the shared scan cache.
  let mut frozenSet : NameHashSet := {}
  for n in arithRun.order do
    frozenSet := frozenSet.insert n
  reportSize "arithmetic including shared dependencies" arithRun
  reportSplit "initial closed" initial arithRun
  let mut incumbent := base
  let mut best := initial
  let mut wins : Nat := 0
  for i in [:rounds] do
    let xs ← pickFrontier (← getEnv) best incumbent.name frozenSet
    if xs.isEmpty then break
    let body := expandProofs xs incumbent.value
    let specializedBody := betaHeadOnce body
    let alternatives := if specializedBody == body then #[body] else #[body, specializedBody]
    let prev := best.nodes
    for j in [:alternatives.size] do
      let dest := Name.num `RHRed.AnalyticDescent.Trial (2*i+j)
      let candidate : TheoremVal :=
        { base with name := dest, value := alternatives[j]!, all := [dest] }
      addDecl (.thmDecl candidate)
      let current ← getEnv
      let some (.thmInfo checked) := current.find? dest | throwError "Missing trial"
      unless checked.type == base.type do throwError "Changed theorem type"
      let axList ← collectAxioms dest
      unless axList.size == expected.size && axList.all (fun a => expected.contains a) do
        throwError "Changed axiom set at {dest}"
      let measured ← scan current dest initial.graph
      unless measured.order.contains provider do throwError "Arithmetic argument lost"
      if measured.order.contains start || measured.order.contains `RHInterchange.directRH then
        throwError "Unexpected baseline dependency"
      reportSplit s!"trial {i+1}.{j+1}" measured arithRun
      if measured.nodes < best.nodes then
        best := measured
        incumbent := checked
    if best.nodes >= prev then
      logInfo m!"RHRed no strict saving in round {i+1}, keeping {incumbent.name}"
      break
    wins := wins + 1
    logInfo m!"RHRed round {i+1}, expanded {xs.size}, saved {prev - best.nodes} compound nodes"
  let dest := `RHRed.AnalyticDescent.bestRH
  addDecl (.thmDecl { base with name := dest, value := incumbent.value, all := [dest] })
  checkAxioms dest
  let actual ← collectAxioms dest
  unless actual.size == expected.size && actual.all (fun a => expected.contains a) do
    throwError "Final axiom mismatch"
  let finalScore ← scan (← getEnv) dest initial.graph
  unless finalScore.nodes == best.nodes && finalScore.order.contains provider do
    throwError "Final graph differs from winner"
  reportSplit "selected closed" finalScore arithRun
  let saved := initial.nodes - finalScore.nodes
  logInfo m!"RHRed {wins} strict rounds, {saved} compound nodes saved, approximately {(62 * saved + 50) / 100} ERC"

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <|
  runDescent ``RHRed.reducedRH 12

example : _root_.RiemannHypothesis := RHRed.AnalyticDescent.bestRH
#print axioms RHRed.AnalyticDescent.bestRH

end RHRed.AnalyticDescent
