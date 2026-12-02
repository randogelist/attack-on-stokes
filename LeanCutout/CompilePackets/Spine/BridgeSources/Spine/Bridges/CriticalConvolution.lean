
import Spine.Bridges.SobolevProduct
import Mathlib.Analysis.Fourier.Convolution

namespace AttackOnStokes.Bridges.CriticalConvolution

open Set MeasureTheory SobolevProduct
open scoped ENNReal FourierTransform SchwartzMap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {m : Measure H} [SFinite m] [m.IsAddRightInvariant] [m.IsAddLeftInvariant] [m.IsNegInvariant]

/-- A component of the physical tensor product in frequency coordinates. -/
def coefficient (m : Measure H) (f g : H → ℂ) (z : H) := ∫ x, f x * g (z-x) ∂m

omit [SecondCountableTopology H] [SFinite m] [m.IsAddRightInvariant] in
theorem coefficient_integrable {f g : H → ℂ} (hf : MemLp f 2 m) (hg : MemLp g 2 m) (z : H) :
    Integrable (fun x => f x * g (z-x)) m := by
  have hp : MeasurePreserving (fun x => z-x) m m := by
    simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left m z).comp (Measure.measurePreserving_neg m)
  exact hf.integrable_mul (hg.comp_measurePreserving hp)

omit [BorelSpace H] [SecondCountableTopology H] [SFinite m] [m.IsAddRightInvariant] [m.IsAddLeftInvariant] [m.IsNegInvariant] in
private theorem domination (f g : H → ℂ) (z : H) :
    ‖coefficient m f g z‖ₑ ≤ envelope m (fun x => ‖f x‖ₑ) (fun x => ‖g x‖ₑ) z := by
  simpa only [coefficient,envelope,enorm_mul] using enorm_integral_le_lintegral_enorm (μ:=m) (fun x => f x*g (z-x))

omit [BorelSpace H] [SecondCountableTopology H] [SFinite m] [m.IsAddRightInvariant] [m.IsAddLeftInvariant] [m.IsNegInvariant] in
/-- The nonnegative majorant controls the signed Bochner convolution.
Square integrability gives existence of the actual integral at every output. -/
theorem signed {d : ℕ} {ρ : H → ℝ} {K : ℝ≥0∞}
    (ineq : ∀ f g : H → ℝ≥0∞, Measurable f → Measurable g →
      energy m ρ d (envelope m f g) ≤ K * energy m ρ (d+1) f * energy m ρ (d+1) g)
    {f g : H → ℂ} (hf : Measurable f) (hg : Measurable g) :
    energy m ρ d (fun z => ‖coefficient m f g z‖ₑ) ≤ K *
      energy m ρ (d+1) (fun x => ‖f x‖ₑ) * energy m ρ (d+1) (fun x => ‖g x‖ₑ) := by
  apply le_trans _ (ineq _ _ hf.enorm hg.enorm)
  apply lintegral_mono; intro z
  exact pow_le_pow_left' (mul_le_mul_right (domination f g z) _) 2

/-- On Euclidean Schwartz fields, the signed frequency convolution is
literally the transform of the pointwise product of the original fields. -/
theorem schwartz_product {n : ℕ} (f g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) ξ =
      coefficient volume (fun x => 𝓕 f x) (fun x => 𝓕 g x) ξ := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have neg (v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
      𝓕⁻ v x = 𝓕 v (-x) := by
    simpa only [SchwartzMap.fourierInv_coe,SchwartzMap.fourier_coe] using
      Real.fourierInv_eq_fourier_neg (v : EuclideanSpace ℝ (Fin n) → ℂ) x
  have inv (v : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) : 𝓕 (𝓕 v) (-x) = v x := by
    rw [← neg,FourierTransform.fourierInv_fourier_eq]
  have h : SchwartzMap.pairing B f g = 𝓕⁻ (SchwartzMap.convolution B (𝓕 f) (𝓕 g)) := by
    -- Fourier inversion evaluates the convolution at the sign-reversed frequency.
    apply SchwartzMap.ext; intro x
    rw [SchwartzMap.pairing_apply_apply,neg]
    rw [SchwartzMap.fourier_convolution,SchwartzMap.pairing_apply_apply]
    rw [inv,inv]
  rw [h,FourierTransform.fourier_fourierInv_eq]
  exact SchwartzMap.convolution_apply B (𝓕 f) (𝓕 g) ξ

#print axioms signed
#print axioms schwartz_product

end
end AttackOnStokes.Bridges.CriticalConvolution
