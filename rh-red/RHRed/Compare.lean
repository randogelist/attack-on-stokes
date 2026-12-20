import RHRed.Reduce

/-! Compare checked candidates downstream of the checkpoint engine.
    No scan, plan or batch imports this module. -/

namespace RHRed
open Lean

def reportSize (label : String) (s : Result) : CoreM Unit := do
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

end RHRed
