import RHRed.ProjectedFold

namespace RHRed.ClosedTrials

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <|
  runTrial `RHRed.ClosedTrials.Factorial
    #[(``Data.heightPerRow_le, ``RHRed.FactorialStep.heightPerRow_le)]
    ``RHRed.ClosedTrials.Projection.closedRH

example : RHInterchange.FixedPrimeBound := RHRed.ClosedTrials.Factorial.bound
example : _root_.RiemannHypothesis := RHRed.ClosedTrials.Factorial.closedRH
#print axioms RHRed.ClosedTrials.Factorial.closedRH

end RHRed.ClosedTrials
