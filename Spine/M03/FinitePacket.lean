import Spine.M04.DualGP

/-! M03 quantitative finite-library calibration bridge.
This uses actual corrections in the path Hilbert norm. Native Fourier-band /
temporal construction and the required quantitative approximation are open. -/

namespace AttackOnStokes
open scoped InnerProductSpace
noncomputable section

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- A calibrated finite library approximating the full normal correction
loses exactly the two squared tail terms in the variational identity. -/
theorem finitePacket_of_resolvent_tail (L : X →L[ℝ] Y) (r z : Y)
    (lib : TangentLibrary X) (c : Fin lib.size → ℝ) (η : ℝ)
    (hz : L (L.adjoint z) + z = r)
    (hmass : 2 * η * ‖r‖ ^ 2 ≤ ⟪r, L (L.adjoint z)⟫_ℝ)
    (htail : ‖lib.correction c - L.adjoint z‖ ^ 2 +
      ‖L (lib.correction c - L.adjoint z)‖ ^ 2 ≤ η * ‖r‖ ^ 2) :
    η * ‖r‖ ^ 2 ≤ packetScore L r (lib.correction c) := by
  have he := packetScore_completion L r z (lib.correction c) hz
  nlinarith only [he, hmass, htail]

end
end AttackOnStokes
