import RHRedDiscNext.Radial
import RHRedDiscNextPack.Packing

/-! F. Repack the arithmetic proof only. Retain the analytic criterion verbatim. -/
namespace RHRedDiscNext

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd
  Lean.Elab.Command.liftCoreM
    (Packing.run ``RHRedDiscNext.Radial.originalBaseRH `RHRedDiscNext.arithmeticRH
      ``RHRedDiscNext.Radial.originalBaseRH.Bound ``RHRed.LargeDescent.criterion
      ``RHRedDiscNext.data_of_roots false)

example : _root_.RiemannHypothesis := RHRedDiscNext.arithmeticRH

end RHRedDiscNext
