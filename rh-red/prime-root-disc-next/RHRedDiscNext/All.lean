import RHRedPrimeRootDisc.Compare
import RHRedDiscNext.main
import RHRedDiscNext.Whole

/-!
Optional common import for all seven single-root exports. Only complete
reachable graphs count. The pairwise deltas below are in compound nodes.
-/
namespace RHRedDiscNext.All
open Lean RHRed

private def compare : CoreM Unit := do
  let env ← getEnv
  let rs := #[("A", ``RHRed.RadialCheck.radialRH),
    ("B", ``RHRedPrimeRootDisc.Compare.fixedWidthRH),
    ("C", ``RHRedPrimeRootDisc.Compare.discRH),
    ("D", ``RHRedPrimeRootDisc.Compare.ordinaryRH),
    ("E", ``RHRedDiscNext.Radial.originalBaseRH),
    ("F", ``RHRedDiscNext.arithmeticRH),
    ("G", ``RHRedDiscNext.wholeRH)]
  let mut cache ← restoredGraph env
  -- The three original alternatives have the ordinary window interface.
  -- Check each provider where it still has its original declaration name.
  for (root, window) in #[
      (``RHRedPrimeRootDisc.Compare.fixedWidthRH, ``RHRedPrimeRoot.prime_window),
      (``RHRedPrimeRootDisc.Compare.discRH, ``RHRedPrimeRootDisc.prime_window),
      (``RHRedPrimeRootDisc.Compare.ordinaryRH, ``RHRedPrimeRootDisc.ordinary_window)] do
    let joint := Name.str root "Joint"
    let pre ← scan env joint cache
    RHRedDiscNext.Radial.checkWindow env pre joint (some window)
    cache := pre.graph
  let mut sizes : Array Int := #[]
  for (tag, root) in rs do
    let some (.thmInfo th) := env.find? root | throwError "Missing theorem {root}"
    unless th.type.isConstOf `RiemannHypothesis do throwError "Different type at {root}"
    let s ← scan env root cache
    cache := s.graph
    for (_, other) in rs do
      if other != root && s.order.contains other then throwError "Used {other} in {root}"
    sizes := sizes.push (Int.ofNat s.nodes)
    logInfo m!"DiscNext {tag} {root} declarations {s.order.size}, compound nodes {s.nodes}"
  let [a, _, c, _, e, f, g] := sizes.toList | throwError "Incomplete comparison"
  logInfo m!"DiscNext compound node deltas E-C {e-c}, F-E {f-e}, G-E {g-e}, G-F {g-f}"
  logInfo m!"DiscNext vs RadialCheck E-A {e-a}, F-A {f-a}, G-A {g-a}"

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM compare

end RHRedDiscNext.All
