import RHInterchange
import RHRed.Reduce

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <|
  RHRed.discover ``RHInterchange.directRH
