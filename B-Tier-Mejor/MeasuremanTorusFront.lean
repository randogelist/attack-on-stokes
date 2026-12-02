import MeasuremanTorus
import MethbokeAddon.FDSN.ForcedFourierEvolution
import MethbokeAddon.WeakFouriermanB.FiniteCapGluing

set_option autoImplicit false

open Set MeasureTheory SingularClosure MethbokeAddon.FDSN MethbokeAddon.WeakFouriermanB
open scoped ContDiff ENNReal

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

/-- The inverse-norm inequality on a closed interval strictly inside the
lifetime of the physical solution. The Sobolev path represents the literal
Fourier coefficients throughout the interval. -/
theorem finiteFront_inverseNorm_energy {ν T finish : ℝ} {a : Field}
    {u : Velocity} {p : Pressure} (H : InitialClassicalFront ν T a u p)
    (hν : 0 ≤ ν) (hfinish : 0 ≤ finish) (hinside : finish < T)
    {c : ℝ → TorusSobolev 0} (hc : ContinuousOn c (Icc 0 finish))
    (hcoeff : ∀ t ∈ Icc 0 finish, (c t).val = datumFourierCoeff (u t)) :
    (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c finish) k‖ / ENNReal.ofReal (torusFrequencyNorm k)
      ∂Measure.count) +
      ENNReal.ofReal (ν * (2 * Real.pi) ^ 2) * (∫⁻ t in Ioc 0 finish,
        ∫⁻ k, ENNReal.ofReal (torusFrequencyNorm k) * ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖
          ∂Measure.count) ≤
    (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c 0) k‖ / ENNReal.ofReal (torusFrequencyNorm k)
      ∂Measure.count) +
      ENNReal.ofReal (18 * Real.pi) * (∫⁻ t in Ioc 0 finish,
        (∫⁻ k, ENNReal.ofReal ‖torusVelocityCoeff (c t) k‖ ∂Measure.count) ^ 2) := by
  apply torus_inverseNorm_energy hfinish hν hc
  intro t ht k i
  have htT : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, ht.2.trans hinside⟩
  have hs : (finiteFront_zero_forcing H).sobolevSlice t htT = c t := by
    apply Subtype.ext
    rw [PreterminalNSE.sobolevSlice_coeff, hcoeff t (Ioo_subset_Icc_self ht)]
  rw [← hs]
  apply (finiteFront_projected_hasDerivAt H t htT k i).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  rw [hcoeff r (Ioo_subset_Icc_self hr)]

end Measureman

#print axioms Measureman.finiteFront_projected_hasDerivAt
#print axioms Measureman.finiteFront_inverseNorm_energy
