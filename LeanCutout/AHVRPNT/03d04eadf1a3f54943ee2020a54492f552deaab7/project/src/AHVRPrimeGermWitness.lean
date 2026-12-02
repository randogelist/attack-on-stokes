import AHVRPrimeGermData
import AHVRPrimeSpectralResponse

open scoped Topology CompactlySupported

namespace AHVR

open PrimeReconstruction

theorem zeroCountingMeasure_from_continuedPrimePowers_of_witness {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) {ι : Type} {γ : ι → ℝ}
    (w : CharacterWitness χ ι γ) : ContinuedPrimeReconstruction χ := by
  exact continuedPrimeReconstruction_of_nonvanishing_and_limit χ hp w.completion_ne_zero_right
    (zeroStatistic_from_logDerivative χ w)

/-- For each primitive character, AHVR yields the arithmetic reconstruction
through analytic continuation of the prime-power response. -/
theorem zeroCountingMeasure_from_continuedPrimePowers (hAHVR : ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    ContinuedPrimeReconstruction χ := by
  obtain ⟨ι, γ, w⟩ := hAHVR q χ hp
  exact zeroCountingMeasure_from_continuedPrimePowers_of_witness χ hp w

end AHVR
