import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Liouville

/-! Orthogonality to compact Laplacian tests forces each scalar
coordinate of the physical L² field to vanish. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative.PWBridges.Native
open CXCore Deterministic

theorem dense {d : ℕ} (hd : 2 ≤ d) : Dense (laplaceTests d) :=
  PW.CompactTests.dense (PW.scalarLiouville hd)

end MMSMPhysical.LocalNative.PWBridges.Native
end
