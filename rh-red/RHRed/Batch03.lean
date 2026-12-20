import RHRed.Batch02

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <|
  RHRed.rewriteBatch ``RHInterchange.directRH `RHRed.reducedRH 2
