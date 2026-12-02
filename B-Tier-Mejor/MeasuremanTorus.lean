import SingularClosure.PhysicalNSEIdentity

open SingularClosure

namespace Measureman

/-- The native smooth T³ convection plus pressure gradient has the
Leray-projected full convolution coefficients. -/
theorem torus_projectedTransport_coeff (c : TorusSobolev 0)
    (hc : ∀ s : ℕ, Memℓp (sobolevWeightedCoeff s c.val) 2)
    (hreal : SpectralReality c.val) (hsol : SpectralSolenoidal c.val) :
    datumFourierCoeff
        (convection (smoothFourierSynthesis c.val) + SingularClosure.gradient (fullTransportPressure c)) =
      fun k => coefficientLeray k (fullTransportCoefficients c k) := by
  have hvelocity := smoothFourierSynthesis_contDiff c.val (ALL_SOBOLEV_IMP_RAPID_SCALAR c.val hc)
  have hconv := (convection_contDiff _ hvelocity).continuous
  have hgradient : Continuous (SingularClosure.gradient (fullTransportPressure c)) := by
    change Continuous (SingularClosure.gradient (infiniteTransportPressure (fullTransportCoefficients c)))
    rw [infiniteTransportPressure_gradient _ (divergenceTransport_rapid c hc hreal hsol)]
    exact (smoothFourierSynthesis_contDiff _
      (infinitePressureGradient_rapid _ (divergenceTransport_rapid c hc hreal hsol))).continuous
  rw [datumFourierCoeff_add _ _ hconv hgradient,
    smoothFourierSynthesis_convection_coeff c hc hreal hsol,
    fullTransportPressure_gradient_coeff c hc hreal hsol]
  funext k i
  simp only [Pi.add_apply]
  ring

end Measureman

#print axioms Measureman.torus_projectedTransport_coeff
