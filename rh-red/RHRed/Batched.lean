import RHRed.Batch08
import RHRed.Finite
import RHRed.Compare

/-! Compare two closed RH endpoints and separately check the square criterion. -/

#print axioms RHRed.fromSquareBound

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <|
  RHRed.compareProofs ``RHInterchange.directRH `RHRed.reducedRH ``RHRed.fromSquareBound

example : _root_.RiemannHypothesis := RHRed.reducedRH
#print axioms RHRed.reducedRH
