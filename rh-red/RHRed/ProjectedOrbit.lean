import RHRed.ProjectedRadial
import RHRed.RadialOrbit

namespace RHRed.ClosedTrials

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <|
  runTrial `RHRed.ClosedTrials.Orbit
    #[(``Data.heightPerRow_le, ``RHRed.FactorialStep.heightPerRow_le),
      (``Data.remainder_eq, ``RHRed.RadialOrbit.remainder_eq)]
    ``RHRed.ClosedTrials.Radial.closedRH

example : RHInterchange.FixedPrimeBound := RHRed.ClosedTrials.Orbit.bound
example : _root_.RiemannHypothesis := RHRed.ClosedTrials.Orbit.closedRH
#print axioms RHRed.ClosedTrials.Orbit.closedRH

end RHRed.ClosedTrials
