import MethbokeAddon.FDSN.ForcedFourierEvolution
import MethbokeAddon.WeakFouriermanB.FiniteCapGluing

set_option autoImplicit false

open Set SingularClosure MethbokeAddon.FDSN MethbokeAddon.WeakFouriermanB
open scoped ContDiff

namespace Measureman

/-- Regard the physical finite front as a solution with zero external force. -/
theorem finiteFront_zero_forcing {ν T : ℝ} {a : Field} {u : Velocity} {p : Pressure}
    (H : InitialClassicalFront ν T a u p) :
    PreterminalNSE ν T u p (fun _ _ => 0) := by
  refine ⟨H.velocity_smooth, H.pressure_smooth, H.velocity_periodic,
    H.pressure_periodic, H.divergence_free, ?_⟩
  intro t ht x
  simpa only [add_zero] using H.equation t ht x

/-- The actual finite-front Fourier coefficients obey the native projected ODE. -/
theorem finiteFront_projected_hasDerivAt {ν T : ℝ} {a : Field} {u : Velocity} {p : Pressure}
    (H : InitialClassicalFront ν T a u p)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) (k : Frequency) (i : Fin 3) :
    HasDerivAt (fun r => datumFourierCoeff (u r) k i)
      (fullFourierRhs ν ((finiteFront_zero_forcing H).sobolevSlice t ht) k i) t := by
  have derivative := (finiteFront_zero_forcing H).projected_fourier_hasDerivAt
    t ht continuous_const k i
  have hzero : (datumFourierCoeff (fun _ => 0) k) = 0 := by
    funext j
    simp [datumFourierCoeff, datumFourierIntegrand]
  rw [hzero, coefficientLeray_zero] at derivative
  unfold fullTransportCoefficients at derivative
  simpa [fullFourierRhs, fullTransportCoefficients, PreterminalNSE.sobolevSlice_coeff,
    laplacianFrequency, mul_assoc] using derivative

end Measureman

#print axioms Measureman.finiteFront_projected_hasDerivAt
