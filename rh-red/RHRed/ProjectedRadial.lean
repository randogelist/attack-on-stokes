import RHRed.ProjectedFactor
import RHRed.Radial

namespace RHRed.ClosedTrials

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <|
  runTrial `RHRed.ClosedTrials.Radial
    #[(``Data.heightPerRow_le, ``RHRed.FactorialStep.heightPerRow_le),
      (``primeError_eq_sum, ``RHRed.Radial.primeError_eq_sum)]
    ``RHRed.ClosedTrials.Factorial.closedRH

example : RHInterchange.FixedPrimeBound := RHRed.ClosedTrials.Radial.bound
example : _root_.RiemannHypothesis := RHRed.ClosedTrials.Radial.closedRH
#print axioms RHRed.ClosedTrials.Radial.closedRH

end RHRed.ClosedTrials
