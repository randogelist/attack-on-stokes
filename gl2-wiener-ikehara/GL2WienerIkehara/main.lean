import GL2WienerIkehara.Spine.Transfer

/-! BX04. The universal field of GL2Improvement.PairingData.
The proof imports no smoothing result from GL2PairingData. -/

set_option autoImplicit false

namespace GL2WienerIkehara

/-- The original proposition, with all five of its hypotheses internal to it. -/
theorem BX04 : GL2Improvement.Boundary.WienerIkehara := by
  intro c H m hc hexp _hm h0 ht
  exact of_pole_germs hc hexp h0 ht

end GL2WienerIkehara
