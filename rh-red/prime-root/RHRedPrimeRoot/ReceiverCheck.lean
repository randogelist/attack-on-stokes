import RHRedPrimeRoot.Spine.Radial
import RHRedPrimeRoot.Receiver
import PrimeRootPacking

/-! Compare just the two routes from the same PrimeRoot bound to RH.
The joint packing stage and its other substitutions are outside this test.
Build separately with `+RHRedPrimeRoot.ReceiverCheck:leanArts`. -/

namespace RHRedPrimeRoot.ReceiverCheck
open Lean PrimeRootPacking

theorem control : _root_.RiemannHypothesis :=
  RHInterchange.fromFixedBound RHRedPrimeRoot.fixedBound

theorem candidate : _root_.RiemannHypothesis :=
  RHRedPrimeRoot.Receiver.fromFixedBound RHRedPrimeRoot.fixedBound

private def compare : CoreM Unit := do
  let env ← getEnv
  let started ← IO.monoMsNow
  let bound ← scanClosure env ``RHRedPrimeRoot.fixedBound {}
  let old ← scanClosure env ``control bound.graph
  let alt ← scanClosure env ``candidate old.graph
  let left ← scanClosure env ``RHInterchange.fromFixedBound alt.graph
  let right ← scanClosure env ``RHRedPrimeRoot.Receiver.fromFixedBound alt.graph
  unless !right.order.contains ``RHInterchange.fromFixedBound &&
      !right.order.contains ``RHRedPrimeRoot.fixedBound do
    throwError "Receiver uses the control or the supplier"
  for (r, receiver, other) in #[
      (old, ``RHInterchange.fromFixedBound, ``candidate),
      (alt, ``RHRedPrimeRoot.Receiver.fromFixedBound, ``control)] do
    for n in #[receiver, ``RHRedPrimeRoot.fixedBound, ``RHRedPrimeRoot.prime_window,
        ``RHRedPrimeRoot.uniform_prime_root_window, ``RHRedPrimeRoot.fixed_log_root_window,
        ``PrimeSeedAdmissibility.IsPrimeRoot] do
      unless r.order.contains n do throwError "Lost dependency {n}"
    for n in #[other, `RHInterchange.directRH, `RHRedWeakPNT.radialRH, `New.grh,
        `riemannHypothesis, `exists_data, `sorryAx] do
      if r.order.contains n then throwError "Unexpected dependency {n}"
  for n in #[``control, ``candidate] do
    let axs ← collectAxioms n
    unless axs.size == 3 && [``propext, ``Classical.choice, ``Quot.sound].all
        (fun ax => axs.contains ax) do throwError "Unexpected axioms for {n}"
    logInfo m!"PrimeRoot receiver {n} axioms {axs}"
  let a := old.nodes - bound.nodes - old.graph[``control]!.size
  let b := alt.nodes - bound.nodes - alt.graph[``candidate]!.size
  let finished ← IO.monoMsNow
  logInfo m!"PrimeRoot receiver standalone {left.nodes} → {right.nodes}, beyond fixedBound {a} → {b}, arithmetic {bound.nodes}"
  logInfo m!"PrimeRoot receiver closed {old.nodes} → {alt.nodes}, declarations {old.order.size} → {alt.order.size}, comparisonMs={finished - started}"
  let winner := if b < a then ``RHRedPrimeRoot.Receiver.fromFixedBound else ``RHInterchange.fromFixedBound
  logInfo m!"PrimeRoot receiver preferred {winner}"

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM compare

end RHRedPrimeRoot.ReceiverCheck
