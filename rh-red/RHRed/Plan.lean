import RHRed.Scan01
import RHRed.Scan02
import RHRed.Scan03
import RHRed.Scan04

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <|
  RHRed.prepare ``RHInterchange.directRH
