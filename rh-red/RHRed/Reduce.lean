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

/-- Every checkpoint belongs to its importing Lean module. Lake invalidates
    downstream modules if a dependency or toolchain changes. -/
private inductive Checkpoint where
  | catalog (items : Array Name)
  | part (index : Nat) (rows : Array (Name × Entry))
  | plan (batches : Array (Array (Name × Nat)))
  | progress (index : Nat) (pairs : Array (Name × Name)) (smaller : Nat)

private initialize checkpoints : SimplePersistentEnvExtension Checkpoint (Array Checkpoint) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun xs x => xs.push x
    addImportedFn := fun arrays => arrays.flatten
  }

private def save (c : Checkpoint) : CoreM Unit :=
  modifyEnv fun env => checkpoints.addEntry env c

private def scanCount : Nat := 4
private def batchCount : Nat := 8

/-- Discover references cheaply. The full scan additionally follows projection
    owners. Any additional dependencies are measured when merging the parts. -/
def discover (root : Name) : CoreM Unit := do
  let env ← getEnv
  let some (.thmInfo original) := env.find? root | throwError "Missing baseline theorem {root}"
  unless original.type.isConstOf `RiemannHypothesis do
    throwError "Baseline must be the closed Mathlib RH statement"
  checkAxioms root
  let mut seen : NameHashSet := {}
  let mut todo := #[root]
  let mut items := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    items := items.push n
    for d in ci.type.getUsedConstants do
      if !seen.contains d then todo := todo.push d
    if let some v := ci.value? (allowOpaque := true) then
      for d in v.getUsedConstants do
        if !seen.contains d then todo := todo.push d
  save (.catalog items)
  logInfo m!"RHRed indexed {items.size} declarations for {scanCount} scan parts"

def scanPart (index : Nat) : CoreM Unit := do
  let env ← getEnv
  unless index < scanCount do throwError "Invalid scan part"
  let mut rows : Array (Name × Entry) := #[]
  let mut nodes : Nat := 0
  for c in checkpoints.getState env do
    if let .catalog items := c then
      for i in [index:items.size:scanCount] do
        let n := items[i]!
        let some ci := env.find? n | throwError "Missing scan entry {n}"
        let entry ← inspectDecl ci
        rows := rows.push (n, entry)
        nodes := nodes + entry.size
  if rows.isEmpty then throwError "Missing RHRed index"
  save (.part index rows)
  logInfo m!"RHRed scan {index + 1}/{scanCount}, {rows.size} declarations, {nodes} nodes"

private def restoredGraph (env : Environment) : CoreM Graph := do
  let mut cache : Graph := {}
  let mut parts : Std.HashSet Nat := {}
  let mut expected : Nat := 0
  for c in checkpoints.getState env do
    match c with
    | .catalog items => expected := items.size
    | .part index rows =>
      if parts.contains index || index >= scanCount then throwError "Invalid scan partition"
      parts := parts.insert index
      for (n, entry) in rows do
        if cache.contains n then throwError "Repeated declaration {n}"
        cache := cache.insert n entry
    | _ => pure ()
  unless parts.size == scanCount && cache.size == expected do
    throwError "Incomplete RHRed scan"
  return cache

/-- Split the dependency order by cumulative node count. The last batch
    contains the closed root. Empty batches are valid for small inputs. -/
def prepare (root : Name) : CoreM Unit := do
  let env ← getEnv
  let before ← scan env root (← restoredGraph env)
  let keep := frozen env before
  let work := before.order.filter fun n => !keep.contains n
  unless work.back? == some root do throwError "Missing closed root"
  let total := work.foldl (fun acc n => acc + before.graph[n]!.size) (0 : Nat)
  let mut batches : Array (Array (Name × Nat)) := Array.replicate batchCount #[]
  let mut used : Nat := 0
  for n in work do
    let size := before.graph[n]!.size
    let idx := if n == root then batchCount - 1 else
      min (batchCount - 1) (used * batchCount / max 1 total)
    batches := batches.modify idx fun xs => xs.push (n, size)
    used := used + size
  save (.plan batches)
  logInfo m!"RHRed planned {work.size} theorems, {total} nodes in {batchCount} batches"

private def prior (env : Environment) (expected : Nat) : CoreM (Rewrite.Renames × Nat) := do
  let mut names : Rewrite.Renames := {}
  let mut smaller : Nat := 0
  let mut seen : Std.HashSet Nat := {}
  for c in checkpoints.getState env do
    if let .progress index pairs delta := c then
      if seen.contains index || index >= expected then throwError "Invalid rewrite checkpoint"
      seen := seen.insert index
      smaller := smaller + delta
      for (n, dest) in pairs do
        if names.contains n || !env.contains dest then throwError "Bad mapping for {n}"
        names := names.insert n dest
  unless seen.size == expected do throwError "Incomplete rewrite history"
  return (names, smaller)

/-- Use the checked declarations imported from preceding batches. -/
def rewriteBatch (root target : Name) (index : Nat) : CoreM Unit := do
  let env ← getEnv
  let (initial, _) ← prior env index
  let mut names := initial
  let mut pairs : Array (Name × Name) := #[]
  let mut changed : Nat := 0
  let mut batches : Array (Array (Name × Nat)) := #[]
  for c in checkpoints.getState env do
    if let .plan blocks := c then batches := blocks
  unless batches.size == batchCount && index < batchCount do throwError "Missing RHRed plan"
  let work := batches[index]!
  for (n, oldSize) in work do
    let some (.thmInfo old) := env.find? n | throwError "Expected theorem {n}"
    let nextName := if n == root then target else Name.num `RHRed.Proofs names.size
    let mut body := Rewrite.shrink names old.value
    if body == old.value && n != root then continue
    let candidate : TheoremVal := { old with name := nextName, value := body, all := [nextName] }
    let test ← inspectDecl (.thmInfo candidate)
    if test.size > oldSize then
      body := Rewrite.redirect names old.value
      if body == old.value && n != root then continue
    else if test.size < oldSize then
      changed := changed + 1
    addDecl (.thmDecl { candidate with value := body })
    names := names.insert n nextName
    pairs := pairs.push (n, nextName)
  save (.progress index pairs changed)
  logInfo m!"RHRed batch {index + 1}/{batchCount}, examined {work.size}, rebuilt {pairs.size}, smaller {changed}"

private def reportSize (label : String) (s : Result) : CoreM Unit := do
  let estimate : Nat := (62 * s.nodes + 50) / 100
  logInfo m!"RHRed {label}, {s.order.size} declarations, {s.nodes} compound nodes, {estimate} estimated ERC"

/-- Compare complete reachable graphs after all eight checkpoints. -/
def compareProofs (root target criterion : Name) : CoreM Unit := do
  let env ← getEnv
  let (names, changed) ← prior env batchCount
  unless names[root]? == some target do throwError "The closed target was not rebuilt"
  let before ← scan env root (← restoredGraph env)
  let conditional ← scan env criterion before.graph
  reportSize s!"conditional {criterion} only" conditional
  let after ← scan (← getEnv) target before.graph
  checkAxioms target
  unless (← collectAxioms root) == (← collectAxioms target) do
    throwError "Changed axiom set"
  reportSize "baseline" before
  reportSize "candidate" after
  logInfo m!"RHRed rebuilt {names.size} proofs, {changed} locally smaller"
  if after.nodes < before.nodes then
    let saved := before.nodes - after.nodes
    logInfo m!"RHRed saved {saved} compound nodes, approximately {(62 * saved + 50) / 100} ERC"
  else
    logWarning "RHRed did not reduce total compound nodes. Keep the baseline."

/-- Compare each implication to the unmodified closed proof. Reject any
dependency on the old arithmetic provider, even through a wrapper theorem.
The cost of proving an implication's hypothesis is still outstanding. -/
def compareRoutes (root : Name) (routes : List Name) (via direct provider closed : Name) :
    CoreM Unit := do
  let env ← getEnv
  checkAxioms root
  let base ← scan env root (← restoredGraph env)
  reportSize "closed baseline" base
  let mut cache := base.graph
  for route in routes ++ [via, direct] do
    checkAxioms route
    let r ← scan env route cache
    cache := r.graph
    let mut shared : Nat := 0
    for n in r.order do
      if n == root || n == `riemannHypothesis || n == `New.grh ||
          n == `RHRed.reducedRH || (`RHNative.CompactPrimeError).isPrefixOf n then
        throwError "Route {route} reuses {n}"
      if let some entry := base.graph[n]? then shared := shared + entry.size
    reportSize s!"conditional {route}" r
    logInfo m!"RHRed {route}, shared {shared}, baseline only {base.nodes - shared}, route only {r.nodes - shared} compound nodes"
  let some (.thmInfo a) := env.find? via | throwError "Missing theorem {via}"
  let some (.thmInfo b) := env.find? direct | throwError "Missing theorem {direct}"
  unless a.type == b.type do throwError "The route statements differ"
  let older ← scan env via cache
  let newer ← scan env direct cache
  let mut oldNames : NameHashSet := {}
  for n in older.order do oldNames := oldNames.insert n
  let mut common : Nat := 0
  for n in newer.order do
    if (`NativeGRHCyclotomic).isPrefixOf n ||
        n == `NativePrimeBridge.normalizedRate_iff_boundedPrimitive ||
        n == `NativeGRHRate.normalizedRate_of_integratedDeficit then
      throwError "Direct proof still uses {n}"
    if oldNames.contains n then common := common + cache[n]!.size
  logInfo m!"RHRed same statement {via} and {direct}, removed {older.nodes - common}, added {newer.nodes - common} compound nodes"
  if newer.nodes < older.nodes then
    let saved := older.nodes - newer.nodes
    logInfo m!"RHRed same-input saving {saved} compound nodes, approximately {(62 * saved + 50) / 100} ERC"
  else
    logWarning "Keep the product route for this hypothesis."
  let some (.thmInfo p) := env.find? provider | throwError "Missing provider {provider}"
  let some (.thmInfo c) := env.find? closed | throwError "Missing endpoint {closed}"
  unless p.type.isConstOf `RHRed.PrimeSquareLower && c.type.isConstOf `RiemannHypothesis do
    throwError "Expected the closed prime square estimate and ordinary RH"
  for proof in [provider, closed] do
    checkAxioms proof
    let r ← scan env proof cache
    cache := r.graph
    for n in r.order do
      if n == root || n == `riemannHypothesis || n == `New.grh ||
          n == `RHRed.reducedRH || n == `RHInterchange.fromFixedBound ||
          n == `RHNative.riemannHypothesis_fromCompactArithmetic then
        throwError "Closed route {proof} reuses {n}"
    unless r.order.contains `RHNative.CompactPrimeError.eventually_primeError_le_rpow do
      throwError "Expected compact prime estimate in {proof}"
    if proof == closed then
      unless r.order.contains provider && r.order.contains direct do
        throwError "Missing the arithmetic or the analytic step"
    reportSize s!"closed {proof}" r
    logInfo m!"RHRed {proof} compact prime estimate present, named RH and GRH providers absent"
    if r.nodes ≥ base.nodes then
      logInfo m!"RHRed {proof} adds {r.nodes - base.nodes} compound nodes over baseline"
    else
      logInfo m!"RHRed {proof} saves {base.nodes - r.nodes} compound nodes against baseline"


/-! Each step substitutes one proved mathematical lemma and rebuilds just
    its theorem consumers. No expression simplifier runs in this comparison. -/

structure Exchange where
  oldLemma : Name
  newLemma : Name
  via : Name
  target : Name
  arithmetic : Bool
  exclude : Name

private def exchange (s : Result) (root anchor : Name) (step : Exchange) : CoreM Unit := do
  let env ← getEnv
  let some (.thmInfo a) := env.find? step.oldLemma | throwError "Missing {step.oldLemma}"
  let some (.thmInfo b) := env.find? step.newLemma | throwError "Missing {step.newLemma}"
  -- A kernel-checked application also tests definitional equality of the
  -- two input types, without letting a specialization slip into the scan.
  let witness := Name.str step.target "inputCheck"
  let cert := mkConst b.name (a.levelParams.map Level.param)
  addDecl (.thmDecl { a with name := witness, all := [witness], value := cert })
  let mut names : Rewrite.Renames := {}
  names := names.insert step.oldLemma step.newLemma
  for n in s.order do
    if n == step.oldLemma then continue
    unless s.graph[n]!.deps.any (fun d => names.contains d) do continue
    let some (.thmInfo old) := env.find? n | throwError "Expected theorem {n}"
    let body := Rewrite.redirect names old.value
    if body == old.value then continue
    let dest := if n == root then step.target else if n == anchor then step.via
      else if n == `exists_data && step.target == `RHRed.powerRH then `RHRed.powerData
      else Name.num (Name.str step.target "Proof") names.size
    addDecl (.thmDecl { old with name := dest, value := body, all := [dest] })
    names := names.insert n dest
  unless names[root]? == some step.target && names[anchor]? == some step.via do
    throwError "Substitution did not reach both {anchor} and {root}"

/-- Arithmetic first in the accounting only. Everything already reachable
    from that proof is charged once. Also give the analytic theorem alone. -/
private def breakdown (s : Result) (provider criterion : Name) : CoreM Unit := do
  let env ← getEnv
  let p ← scan env provider s.graph
  let c ← scan env criterion s.graph
  unless s.order.contains provider && s.order.contains criterion &&
      !c.order.contains provider && !p.order.contains criterion &&
      s.nodes ≥ c.nodes && s.nodes ≥ p.nodes do
    throwError "Invalid split between {provider} and {criterion}"
  logInfo m!"RHRed split {provider} = {p.nodes}, {criterion} alone = {c.nodes}, extra over arithmetic including assembly = {s.nodes - p.nodes}, shared = {p.nodes + c.nodes + s.graph[s.order.back!]!.size - s.nodes}"

/-- Compare against the previous closed proof and retain a strictly
    decreasing upper bound on the size of the best complete proof. -/
def compete (base arithmetic analytic : Name) (steps : Array Exchange) : CoreM Unit := do
  let env ← getEnv
  let some (.thmInfo goal) := env.find? base | throwError "Missing {base}"
  unless goal.type.isConstOf `RiemannHypothesis do throwError "Wrong goal"
  let axioms ← collectAxioms base
  checkAxioms base
  let mut prev ← scan env base (← restoredGraph env)
  let mut root := base
  let mut p := arithmetic
  let mut c := analytic
  let mut banned := #[`riemannHypothesis, `New.grh, `RHRed.reducedRH, `RHRed.viaPrimeSquares]
  let mut best := prev.nodes
  let mut winner := base
  reportSize s!"benchmark {base}" prev
  breakdown prev p c
  for step in steps do
    exchange prev root (if step.arithmetic then p else c) step
    if step.arithmetic then p := step.via else c := step.via
    let env ← getEnv
    let some (.thmInfo result) := env.find? step.target | throwError "Missing {step.target}"
    unless result.type == goal.type do throwError "Changed goal at {step.target}"
    checkAxioms step.target
    unless (← collectAxioms step.target) == axioms do throwError "Changed axiom list"
    let r ← scan env step.target prev.graph
    banned := ((banned.push root).push step.oldLemma).push step.exclude
    let mut before : NameHashSet := {}
    for n in prev.order do before := before.insert n
    let mut common : Nat := 0
    for n in r.order do
      if banned.contains n then throwError "Unexpected dependency {n} in {step.target}"
      if before.contains n then common := common + r.graph[n]!.size
    unless r.order.contains step.newLemma do throwError "Unused {step.newLemma}"
    reportSize s!"closed {step.target}" r
    breakdown r p c
    logInfo m!"RHRed {step.target} vs {root}, removed {prev.nodes - common}, added {r.nodes - common}"
    if r.nodes < best then
      logInfo m!"RHRed new best {step.target}, saved {best - r.nodes} compound nodes"
      best := r.nodes
      winner := step.target
    else
      logWarning m!"RHRed retain {winner}, challenger missed by {r.nodes - best} nodes"
    prev := r
    root := step.target
  logInfo m!"RHRed best mathematical route {winner}, {best} compound nodes"


/-- Replay the existing eight proof batches on the unchanged part of a
    mathematically different route. The new proofs only have to redirect
    their references to the imported results. -/
def combine (reference mathRoot provider criterion target : Name)
    (forbidden : Array Name) (boundName : Name := `RHRed.finalBound)
    (criterionName : Name := `RHRed.finalCriterion) (destPrefix : Name := `RHRed.Combined)
    : CoreM Unit := do
  let env ← getEnv
  let (initial, _) ← prior env batchCount
  let some (.thmInfo expected) := env.find? reference | throwError "Missing {reference}"
  unless expected.type.isConstOf `RiemannHypothesis do throwError "Wrong reference"
  let before ← scan env reference (← restoredGraph env)
  let route ← scan env mathRoot before.graph
  let mut names := initial
  for n in route.order do
    if initial.contains n then continue
    unless (`RHRed).isPrefixOf n do continue
    let some (.thmInfo old) := env.find? n | continue
    let dest := if n == mathRoot then target else if n == provider then boundName
      else if n == criterion then criterionName else Name.num destPrefix names.size
    let mut body := Rewrite.shrink names old.value
    if body == old.value && n != mathRoot && n != provider && n != criterion then continue
    let th : TheoremVal := { old with name := dest, value := body, all := [dest] }
    if (← inspectDecl (.thmInfo th)).size > route.graph[n]!.size then
      body := Rewrite.redirect names old.value
    addDecl (.thmDecl { th with value := body })
    names := names.insert n dest
  let finalEnv ← getEnv
  let some (.thmInfo t) := finalEnv.find? target | throwError "Missing {target}"
  unless t.type == expected.type do throwError "Changed closed statement"
  checkAxioms target
  unless (← collectAxioms target) == (← collectAxioms reference) do throwError "Axioms differ"
  let result ← scan finalEnv target route.graph
  for n in result.order do
    if n == reference || n == mathRoot || forbidden.contains n then
      throwError "Unexpected dependency {n}"
  reportSize s!"combined reference {reference}" before
  reportSize s!"combined result {target}" result
  breakdown result boundName criterionName
  unless result.nodes < before.nodes && result.nodes < route.nodes do
    if target == `RHRed.combinedRH then throwError "Combined proof did not beat both of its inputs"
    logWarning m!"Retain {reference} over {target}"
    return
  logInfo m!"RHRed combined saved {before.nodes - result.nodes} compound nodes over {reference}"

/-- Compare the arithmetic hypothesis with its proof and with the closed
    route. Charge a dependency only once, including dependencies in types.
    Severing an edge below is a size diagnostic only. -/
def measureTwists (base test supply closed : Name) : CoreM Unit := do
  let env ← getEnv
  let baseline ← scan env base (← restoredGraph env)
  let fit := `exists_isFitFamily
  unless baseline.order.contains fit do throwError "No simultaneous twist construction"
  let cut ← scan env base (baseline.graph.insert fit ⟨0, #[]⟩)
  logInfo m!"RHRed {base} exclusive to {fit} including its statement, {baseline.nodes - cut.nodes} nodes"
  let mut graph := baseline.graph
  for t in [test, supply, closed] do
    checkAxioms t
    let r ← scan env t graph
    graph := r.graph
    for n in r.order do
      if #[base, `RHInterchange.directRH, `riemannHypothesis, `New.grh, `RHRed.combinedRH,
           `RHRed.reducedRH, `Data.integral_forms_long, `RHNative.CompactPrimeError.star_inequality,
           `RHNative.CompactPrimeError.eventually_primeError_le_rpow].contains n then
        throwError "Unexpected dependency {n} of {t}"
      if t == test && #[fit, `denominatorLe_rowBudget, `exists_mFoldTwist_selmerLengthLe,
          `Data.heightLe_volume_ratio_sq, `Data.heightLe_volume_rows].contains n then
        throwError "Twist dependency {n} in conditional theorem {t}"
    unless r.order.contains `Data.exists_family_covolumeSq_le do throwError "Missing rows in {t}"
    if t == test then
      reportSize s!"conditional {t}" r
    else
      unless r.order.contains fit do throwError "Expected the original twist supply in {t}"
      reportSize s!"closed {t}" r
    if t == closed then
      let some (.thmInfo th) := env.find? t | throwError "Missing {t}"
      unless th.type.isConstOf `RiemannHypothesis && r.order.contains test &&
          r.order.contains supply do throwError "Expected both steps of the proof"

end RHRed
