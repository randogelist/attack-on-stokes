import AHVRPrimeSpectralResponse
import AHVRPrimeContinuation
import AHVRPrimeCutoffRate
import Mathlib.MeasureTheory.Integral.CompactlySupported

/-! Weighted prime-power reconstruction: assembly and the exact arithmetic estimate
needed at the moving abscissa. The zero side uses the order of the actual completion.
The spectral and prime statistics use the same test function and the same normalization. -/
noncomputable section

open Filter MeasureTheory Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

def primeStatistic (χ : DirichletCharacter ℂ q) (X : ℕ) (f : C_c(ℝ, ℝ)) : ℝ :=
  weightedStatistic (approxResponse χ X) f

/-- The weighted truncation discrepancy tends to zero, independently of any
enumeration of the zeros. Compact support reduces the estimate to its stated domain. -/
theorem weighted_prime_error_tendsto_zero (χ : DirichletCharacter ℂ q)
    (h : BoundaryPrimeEstimate χ) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => primeStatistic χ X f -
      weightedStatistic (exactResponse χ X) f) atTop (𝓝 0) := by
  obtain ⟨C, _, hK⟩ := h (tsupport (f : ℝ → ℝ)) f.hasCompactSupport
  let b (X : ℕ) := C * primeTailRate 5 X
  let err (X : ℕ) (t : ℝ) := f t * (approxResponse χ X t - exactResponse χ X t)
  have hbase : Integrable (fun t : ℝ => ‖f t‖) := (f.integrable (μ := volume)).norm
  have hev : ∀ᶠ X : ℕ in atTop,
      ‖primeStatistic χ X f - weightedStatistic (exactResponse χ X) f‖ ≤
        ‖Real.pi⁻¹‖ * ((∫ t : ℝ, ‖f t‖) * b X) := by
    filter_upwards [hK, eventually_ge_atTop (2 : ℕ)] with X hKX hX
    have hbound : ∀ᵐ t : ℝ ∂volume, ‖err X t‖ ≤ ‖f t‖ * b X := by
      apply Filter.Eventually.of_forall
      intro t
      by_cases ht : f t = 0
      · simp [err, ht]
      · have hh := hKX t (subset_tsupport (f : ℝ → ℝ) ht)
        simpa only [err, norm_mul, Real.norm_eq_abs] using
          mul_le_mul_of_nonneg_left hh (abs_nonneg (f t))
    have hp : Measurable (responsePoint X) := by
      change Measurable (fun t : ℝ => Complex.mk (1 / 2 + width X) t)
      simp only [Complex.mk_eq_add_mul_I]
      exact measurable_const.add (Complex.continuous_ofReal.measurable.mul measurable_const)
    have hF := Character.completion_differentiable χ
    have htrue : Measurable (exactResponse χ X) :=
      Complex.continuous_re.measurable.comp
        ((hF.deriv.continuous.measurable.comp hp).div (hF.continuous.measurable.comp hp))
    have hmeas : AEStronglyMeasurable (err X) volume :=
      f.continuous.aestronglyMeasurable.mul
        ((approxResponse_aestronglyMeasurable χ X).sub htrue.aestronglyMeasurable)
    have hdiff : Integrable (err X) volume :=
      (hbase.mul_const (b X)).mono' hmeas hbound
    have hi : Integrable (fun t : ℝ => f t * exactResponse χ X t) volume := by
      have ha := (f.continuous.mul (approxResponse_continuous χ hX)).integrable_of_hasCompactSupport
        f.hasCompactSupport.mul_right (μ := volume)
      apply (ha.sub hdiff).congr
      filter_upwards with t
      change f t * approxResponse χ X t - f t * (approxResponse χ X t - exactResponse χ X t) = _
      ring
    have hsum : (fun t : ℝ => f t * approxResponse χ X t) =
        (fun t : ℝ => f t * exactResponse χ X t) + err X := by
      funext t
      change _ = f t * exactResponse χ X t + f t * (_ - _)
      ring
    have he : primeStatistic χ X f - weightedStatistic (exactResponse χ X) f =
        Real.pi⁻¹ * ∫ t, err X t := by
      unfold primeStatistic weightedStatistic
      rw [hsum, integral_add' hi hdiff]
      ring
    have hnorm := norm_integral_le_of_norm_le (hbase.mul_const (b X)) hbound
    rw [integral_mul_const] at hnorm
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hev
  simpa only [mul_zero] using
    (((scaled_primeTailRate_tendsto_zero C 5).const_mul (∫ t : ℝ, ‖f t‖)).const_mul ‖Real.pi⁻¹‖)

end AHVR.PrimeReconstruction

namespace AHVR

open PrimeReconstruction

/-- A reduction with one explicit arithmetic hypothesis. The right hand side counts
the analytic orders of the genuine zeros rather than a freely chosen counting measure. -/
theorem zeroCountingMeasure_from_primePowers_of_boundaryEstimate
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ι : Type} {γ : ι → ℝ}
    (w : CharacterWitness χ ι γ) (h : BoundaryPrimeEstimate χ)
    (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => primeStatistic χ X f) atTop (𝓝 (zeroStatistic χ f)) := by
  have ha := weighted_prime_error_tendsto_zero χ h f
  have hs := zeroStatistic_from_logDerivative χ w f
  simpa only [sub_add_cancel, zero_add] using ha.add hs

end AHVR
