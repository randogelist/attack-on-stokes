import RHRedDiscNext.Radial
import RHRedDiscNextPack.Packing

/-! G. Repack both proofs in one plan, starting from E independently. -/
namespace RHRedDiscNext

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd
  Lean.Elab.Command.liftCoreM
    (Packing.run ``RHRedDiscNext.Radial.originalBaseRH `RHRedDiscNext.wholeRH
      ``RHRedDiscNext.Radial.originalBaseRH.Bound ``RHRed.LargeDescent.criterion
      ``RHRedDiscNext.data_of_roots true)

example : _root_.RiemannHypothesis := RHRedDiscNext.wholeRH

end RHRedDiscNext
