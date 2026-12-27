import MMSMPhysical.LocalNative.PWBridges.Spine.Decoder
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.WholeFacts

/-! Slice bounds include the initial time. The harmonic defect only
needs the open time interval. Both statements allow arbitrary data. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.PWBridges.Native
open CXCore Deterministic

theorem loc : WholeLocal where
  slices := by
    intro d hd ν H hν hH a u p sol
    exact PW.slice hH sol
  harmonic := by
    intro d hd ν H hν hH a u p sol
    exact PW.harmonic hd hν hH sol

end MMSMPhysical.LocalNative.PWBridges.Native
end
