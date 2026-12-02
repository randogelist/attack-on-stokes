import AHVRPrimitiveGRH
import AHVRPrimeBoundary
import AHVRPrimeTruncatedFormula

noncomputable section

namespace AHVR

open Filter PrimeReconstruction
open scoped Topology CompactlySupported

/-- A primitive character's sharp-cutoff statistic recovers the zero divisor
from AHVR, a truncated explicit formula, and multiplicity-weighted zero counts. -/
theorem zeroCountingMeasure_from_primePowers_of_explicitFormula_and_zeroCounts
    (hAHVR : ArithmeticHilbertVectorResolvent) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (hFormula : TruncatedCharacterExplicitFormula χ) (hCounts : CharacterDyadicZeroCount χ)
    (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => primeStatistic χ X f) atTop (𝓝 (zeroStatistic χ f)) := by
  obtain ⟨ι, γ, w⟩ := hAHVR q χ hp
  have hline := primitiveGRH_of_arithmeticHilbertVectorResolvent hAHVR q χ hp
  exact zeroCountingMeasure_from_primePowers_of_characterPNT χ hp w
    (rawCharacterEstimate_of_criticalLine_and_formula χ hline hFormula
      (reciprocalZeroBound_of_criticalLine χ hline hCounts)) f

end AHVR
