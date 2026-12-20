import RHRed.CandidateFold

namespace RHRed.ClosedTrials

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <|
  runTrial `RHRed.ClosedTrials.Projection
    #[]
    ``RHRed.ClosedTrials.joined

example : RHInterchange.FixedPrimeBound := RHRed.ClosedTrials.Projection.bound
example : _root_.RiemannHypothesis := RHRed.ClosedTrials.Projection.closedRH
#print axioms RHRed.ClosedTrials.Projection.closedRH

end RHRed.ClosedTrials
