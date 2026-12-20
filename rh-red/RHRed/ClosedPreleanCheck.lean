import RHRed.RadialOrbitDirect
import RHRed.ProjectedOrbit

/-!
One entry point for the two direct proofs and four folded trials. Only
complete proofs of the same closed target participate in the comparison.
The incumbent comes first and survives ties. The selector only reports
a name, so it adds no wrapper to the measured proof.
-/

namespace RHRed.ClosedTrials
open Lean

private def compareAll : CoreM Unit := do
  let env ← getEnv
  let incumbent := ``RHRed.TransferDescent.bestRH
  let direct := ``RHRed.RadialOrbit.closedRH
  let roots := #[incumbent, ``RHRed.ClosedTrials.joined, direct,
    ``RHRed.ClosedTrials.Projection.closedRH, ``RHRed.ClosedTrials.Factorial.closedRH,
    ``RHRed.ClosedTrials.Radial.closedRH, ``RHRed.ClosedTrials.Orbit.closedRH]
  let some (.thmInfo base) := env.find? incumbent | throwError "Missing incumbent"
  unless base.type.isConstOf `RiemannHypothesis do throwError "Wrong reference type"
  let expected ← collectAxioms incumbent
  let mut graph ← restoredGraph env
  let mut best := incumbent
  let mut bestSize : Nat := 0
  let mut baseSize : Nat := 0
  let mut remaining := roots.size
  for root in roots do
    let some (.thmInfo th) := env.find? root | throwError "Missing theorem {root}"
    unless th.type == base.type do throwError "Changed conclusion at {root}"
    checkAxioms root
    let actual ← collectAxioms root
    unless actual.size == expected.size && actual.all (fun a => expected.contains a) do
      throwError "Changed axiom set at {root}"
    let s ← scan env root graph
    graph := s.graph
    for other in roots do
      if other != root && s.order.contains other then
        throwError "{root} depends on compared endpoint {other}"
    for n in #[`riemannHypothesis, `New.grh, `RHInterchange.directRH, `RHRed.reducedRH,
        `RHRed.projectedRH, `RHRed.combinedRH, `RHRed.LargeDescent.bothRH,
        `RHRed.RadialShell.rh_of_shell, `RHRed.RadialShell.ShellBound] do
      if s.order.contains n then throwError "Unexpected dependency {n} of {root}"
    if root == direct then
      for n in #[``RHRed.Radial.primeError_eq_sum, ``RHRed.RadialOrbit.remainder_eq,
          ``RHNative.CompactPrimeError.star_inequality, ``RHRed.coarseWindow] do
        unless s.order.contains n do throwError "Missing direct arithmetic step {n}"
      for n in #[``Data.remainder_eq, ``primeError_eq_sum, `RHInterchange.fixedBound,
          ``RHNative.CompactPrimeError.eventually_primeError_le_rpow] do
        if s.order.contains n then throwError "Direct proof retained old route {n}"
    if root == incumbent then baseSize := s.nodes
    if root == incumbent || s.nodes < bestSize then
      best := root
      bestSize := s.nodes
    remaining := remaining - 1
    reportSize s!"{root} ({remaining} roots remaining)" s
  logInfo m!"ClosedPreleanCheck best {best}, {bestSize} nodes, saved {baseSize - bestSize} nodes vs {incumbent}"

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM compareAll

end RHRed.ClosedTrials
