import RHInterchange
import RHRed.Finite
import RHRed.PrimeShortcut
import RHRed.DirectSum
import RHRed.Reduce

/-! Compare whole mathematical routes. The separate RHRed.Batched module
retains the proof-rewriting experiment and its closed target. -/

#check RHRed.fromPrimeSquaresDirect
#print RHRed.PrimeSquareLower

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <|
  RHRed.compareRoutes ``RHInterchange.directRH
    [``RHRed.fromSquareBound, ``RHRed.fromHalfPrimitive, ``RHRed.fromProductLower]
    ``RHRed.fromPrimeSquares ``RHRed.fromPrimeSquaresDirect
