import GL2WienerIkehara.main
import GL2WienerIkehara.Spine.Dirac

/-! BX04e. Supply the original GL₂ interface without changing its definition. -/

set_option autoImplicit false

namespace GL2WienerIkehara

theorem smoothingInput : GL2PairingData.SmoothingInput :=
  smoothing_of_wiener BX04

end GL2WienerIkehara
