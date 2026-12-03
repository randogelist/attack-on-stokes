import Main
import RiemannHypothesis.Xi.CompletedLFunctionInstance

/-! Apply the completed-L-function criterion to the compact ordinary RH theorem. -/

namespace HVRCrown

open OverflowResidueRH

/-- The critical-line pullback of Riemann xi has strictly anti-Herglotz
logarithmic derivative throughout the upper half-plane. -/
theorem xiStrictAntiHerglotz :
    StrictAntiHerglotzUHP (logDerivativeResponse EntireXiPullback) :=
  entireXiPullback_onlyRealZeros_iff_strictAntiHerglotz_generic.mp
    (riemannHypothesis_iff_entireXiPullback_zeros_real.mp _root_.riemannHypothesis)

/-- Riemann xi is nonzero and its logarithmic derivative has positive real
part at every point strictly to the right of the critical line. -/
theorem xiLagariasPositivity : EntireXi.LagariasPositivity :=
  entireXi_lagariasPositivity_iff_rightHalfPlaneStrictLogDerivSign.mpr
    (entireXi_rightHalfPlaneStrictLogDerivSign_iff_pullback.mpr xiStrictAntiHerglotz)

end HVRCrown
