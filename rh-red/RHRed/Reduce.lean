import RHRed.Rewrite

/-! Rebuild only the parts of a proof that can shrink without cloning a
    dependency already needed by an unchanged definition or statement. -/

namespace RHRed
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

private def projectModules (env : Environment) : Array Bool :=
  env.header.moduleNames.map fun m =>
    [`New, `Lib, `RHNative, `RHInterchange, `RHCriterion].any (·.isPrefixOf m)

/-- Keep the full dependencies of every non-candidate and every original
    theorem type. A copy of one of these proofs could increase the total. -/
private def frozen (env : Environment) (s : Result) : NameHashSet := Id.run do
  let modules := projectModules env
  let mut todo : Array Name := #[]
  for n in s.order do
    if let some idx := env.getModuleIdxFor? n then
      if modules[idx.toNat]! then
        if let some (.thmInfo info) := env.find? n then
          todo := todo ++ info.type.getUsedConstants
          continue
    todo := todo.push n
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some r := s.graph[n]? then
      for d in r.deps do
        if !seen.contains d then todo := todo.push d
  return seen

private def checkAxioms (root : Name) : CoreM Unit := do
  let axs ← collectAxioms root
  for a in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Unexpected axiom {a} in {root}"
  logInfo m!"{root} axioms {axs}"

/-- Emit fresh kernel-checked declarations. Never change an imported body.
    Fall back to just redirecting references when a local rewrite grows. -/
def reduceProof (root target criterion : Name) : CoreM Unit := do
  let env ← getEnv
  let some (.thmInfo original) := env.find? root | throwError "Missing baseline theorem {root}"
  unless original.type.isConstOf `RiemannHypothesis do
    throwError "Baseline must be the closed Mathlib RH statement"
  checkAxioms root
  let before ← scan env root {}
  let conditional ← scan env criterion before.graph
  logInfo m!"RHRed conditional {criterion} only, {conditional.nodes} compound nodes"
  let keep := frozen env before
  let mut names : Rewrite.Renames := {}
  let mut changed : Nat := 0
  for n in before.order do
    if keep.contains n then continue
    let some (.thmInfo old) := env.find? n | throwError "Expected theorem {n}"
    let nextName := if n == root then target else Name.num `RHRed.Proofs names.size
    let mut body := Rewrite.shrink names old.value
    if body == old.value && n != root then continue
    let candidate : TheoremVal := { old with name := nextName, value := body, all := [nextName] }
    let test ← inspectDecl (.thmInfo candidate)
    let oldSize := before.graph[n]!.size
    if test.size > oldSize then
      body := Rewrite.redirect names old.value
      if body == old.value && n != root then continue
    else if test.size < oldSize then
      changed := changed + 1
    addDecl (.thmDecl { candidate with value := body })
    names := names.insert n nextName
  unless names.contains root do throwError "The closed target was not rebuilt"
  let after ← scan (← getEnv) target before.graph
  checkAxioms target
  unless (← collectAxioms root) == (← collectAxioms target) do
    throwError "Changed axiom set"
  logInfo m!"RHRed baseline {before.order.size} declarations, {before.nodes} compound nodes"
  logInfo m!"RHRed candidate {after.order.size} declarations, {after.nodes} compound nodes"
  logInfo m!"RHRed rebuilt {names.size} proofs, {changed} locally smaller"
  if after.nodes < before.nodes then
    let saved := before.nodes - after.nodes
    logInfo m!"RHRed saved {saved} compound nodes, approximately {(62 * saved + 50) / 100} ERC"
  else
    logWarning "RHRed did not reduce total compound nodes. Keep the baseline."

end RHRed
