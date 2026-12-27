import MMSMPhysical.LocalNative.PWBridges.Spine.Assembly
import MMSMPhysical.LocalNative.PWBridges.Native.Spine.Initial
import MMSMPhysical.LocalNative.PWBridges.Native.Spine.Periodic
import MMSMPhysical.LocalNative.PWBridges.Native.Spine.Angular
import MMSMPhysical.LocalNative.PWBridges.Native.Spine.Fourier
import MMSMPhysical.LocalNative.PWBridges.Native.Spine.Density
import MMSMPhysical.LocalNative.PWBridges.Native.Spine.Local

/-! One witness for the original ten fields. Each force proof refers
to the observation constructed in the preceding field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.PWBridges.Native
open CXCore Deterministic

def analyticData : AnalyticData where
  transform := Native.transform
  datum := Native.datum
  modes := Native.modes
  torusObs := Native.torusObs
  torusForce := Native.torusForce
  wholeObs := Native.wholeObs
  wholeForce := Native.wholeForce
  fourier := Native.fourier
  dense := fun {_} hd => Native.dense hd
  loc := Native.loc

/-- Route both deterministic witnesses through the original bridge. -/
def analysis : CXCore.LocalAnalysis :=
  Deterministic.localAnalysis analyticData.physical analyticData.whole

end MMSMPhysical.LocalNative.PWBridges.Native
end
