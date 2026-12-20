import RHRed.Scan01
import RHRed.Scan02
import RHRed.Scan03
import RHRed.Scan04
import RHRed.Finite
import RHRed.PrimeShortcut
import RHRed.DirectSum
import RHRed.Provider
import RHRed.Compare
import RHRed.Combined
import RHRed.FitCheck

/-! Compare whole mathematical routes. The separate RHRed.Batched module
retains the proof-rewriting experiment and its closed target. -/

#check RHRed.fromPrimeSquaresDirect
#print RHRed.PrimeSquareLower

private def measureRoutes : Lean.CoreM Unit :=
  RHRed.compareRoutes ``RHInterchange.directRH
    [``RHRed.fromSquareBound, ``RHRed.fromHalfPrimitive, ``RHRed.fromProductLower]
    ``RHRed.fromPrimeSquares ``RHRed.fromPrimeSquaresDirect
    ``RHRed.primeSquareLower ``RHRed.viaPrimeSquares

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM measureRoutes
