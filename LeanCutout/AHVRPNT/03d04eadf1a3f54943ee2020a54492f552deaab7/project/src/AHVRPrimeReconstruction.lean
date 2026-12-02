import AHVRPrimeSpectralResponse
import AHVRPrimeContinuation
import AHVRPrimeCutoffRate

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
  have lim := weightedStatistic_sub_tendsto_zero f
    (fun X => (exactResponse_measurable χ X).aestronglyMeasurable)
    ((eventually_ge_atTop (2 : ℕ)).mono fun X hX => approxResponse_continuous χ hX)
  have hopen (ε : ℝ) (hε : 0 < ε) := (scaled_primeTailRate_tendsto_zero C 5).eventually_lt_const hε
  have herr := lim (fun ε hε => by
    filter_upwards [hK, hopen ε hε] with X hKX hX
    intro t ht
    rw [abs_sub_comm]
    exact (hKX t ht).trans hX.le)
  simpa only [neg_sub, neg_zero, primeStatistic] using herr.neg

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
