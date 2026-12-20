import RHRedURH
import RHRed.RadialOrbitDirect
import RHRed.ProjectedOrbit

/-!
Compare each RH proof alone and in three fixed receiver applications.
Only declaration entries are cached. Every scan starts a fresh traversal.
The marginal cost includes the application, whose own size is also reported.
All counts are compound nodes. The first minimum wins ties.
-/

namespace RHRedURH.Check
open Lean

private def suppliers : Array Name := #[
  ``RHRed.RadialCheck.radialRH, ``RHRed.TransferDescent.bestRH,
  ``RHRed.ClosedTrials.joined, ``RHRed.RadialOrbit.closedRH,
  ``RHRed.ClosedTrials.Projection.closedRH, ``RHRed.ClosedTrials.Factorial.closedRH,
  ``RHRed.ClosedTrials.Radial.closedRH, ``RHRed.ClosedTrials.Orbit.closedRH]

private def standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

private def proofAt (n : Name) : CoreM TheoremVal := do
  let some (.thmInfo th) := (← getEnv).find? n | throwError "Missing theorem {n}"
  return th

private def checkedScan (root target : Name) (expected : Array Name) (graph : RHRed.Graph) :
    CoreM RHRed.Result := do
  let th ← proofAt root
  unless th.type.isConstOf target do throwError "Wrong conclusion at {root}"
  let actual ← collectAxioms root
  unless actual.size == expected.size && actual.all (fun a => expected.contains a) do
    throwError "Unexpected axioms {actual} at {root}, expected {expected}"
  return ← RHRed.scan (← getEnv) root graph

private def winner (target : Name) (sizes : Array Nat) : CoreM Unit := do
  let mut best := 0
  for i in [:suppliers.size] do
    if sizes[i]! < sizes[best]! then best := i
  logInfo m!"RHRedURH {target} best {suppliers[best]!}, {sizes[best]!} nodes, saved {sizes[0]! - sizes[best]!} vs {suppliers[0]!}"

private def compareAll : CoreM Unit := do
  let mut graph ← RHRed.restoredGraph (← getEnv)
  let mut raw : Array Nat := #[]
  for root in suppliers do
    let s ← checkedScan root ``RiemannHypothesis standard graph
    graph := s.graph
    for other in suppliers do
      if other != root && s.order.contains other then
        throwError "Supplier {root} depends on competitor {other}"
    for n in #[`riemannHypothesis, `New.grh, `RHInterchange.directRH, `RHRed.projectedRH,
        `RHRed.reducedRH, `RHRed.combinedRH, `RHRed.LargeDescent.bothRH,
        `RHRed.RadialShell.rh_of_shell, `RHRed.RadialShell.ShellBound] do
      if s.order.contains n then throwError "Unexpected dependency {n} of {root}"
    raw := raw.push s.nodes
    logInfo m!"RHRedURH standalone {root}, {s.nodes} nodes"
  winner ``RiemannHypothesis raw
  let mut remaining := 3 * suppliers.size
  for (template, target) in #[(``RHRedURH.six, ``RHRedURH.Six),
      (``RHRedURH.cofinal, ``RHRedURH.Cofinal), (``RHRedURH.principal, ``RHRedURH.Principal)] do
    let th ← proofAt template
    let .forallE _ domain result _ := th.type | throwError "Expected implication at {template}"
    unless domain.isConstOf ``RiemannHypothesis && result.isConstOf target do
      throwError "Changed receiver type at {template}"
    let expected ← collectAxioms template
    for a in expected do
      unless standard.contains a ||
          (target != ``RHRedURH.Principal && a == ``TheEndOfRH.RHAxioms.RHAX00_FAMILY_DATA) do
        throwError "Unexpected axiom {a} at {template}"
    let base ← RHRed.scan (← getEnv) template graph
    graph := base.graph
    logInfo m!"RHRedURH template {template}, {base.nodes} nodes, axioms {expected}"
    let .str _ label := template | throwError "Expected named receiver"
    let mut full : Array Nat := #[]
    for root in suppliers do
      if base.order.contains root then throwError "Receiver {template} already uses {root}"
      let out := Name.str (Name.str `RHRedURH.Check.applied label) s!"r{full.size}"
      let body := mkApp (mkConst template) (mkConst root)
      addDecl (.thmDecl { th with name := out, type := result, value := body, all := [out] })
      let s ← checkedScan out target expected graph
      graph := s.graph
      unless s.order.contains template && s.order.contains root do
        throwError "Lost receiver or supplier in {out}"
      let wrapper := s.graph[out]!.size
      let marginal := s.nodes - base.nodes
      let alone := raw[full.size]!
      unless base.nodes + wrapper ≤ s.nodes ∧ marginal ≤ alone + wrapper do
        throwError "Invalid graph difference at {out}"
      remaining := remaining - 1
      logInfo m!"RHRedURH {out} via {root}, full {s.nodes}, marginal {marginal}, application {wrapper}, shared {alone + wrapper - marginal}, {remaining} applications remaining"
      full := full.push s.nodes
    winner target full

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM compareAll

end RHRedURH.Check
