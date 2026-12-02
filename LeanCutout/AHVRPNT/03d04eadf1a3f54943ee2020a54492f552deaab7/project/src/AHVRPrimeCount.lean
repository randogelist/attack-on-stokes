import AHVRPrimeDyadicCount
import AHVRPrimeExplicitFormula

noncomputable section

namespace AHVR

open Filter PrimeReconstruction
open scoped Topology CompactlySupported

theorem zeroCountingMeasure_from_primePowers_of_explicitFormula
    (hAHVR : ArithmeticHilbertVectorResolvent) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (hFormula : TruncatedCharacterExplicitFormula χ) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => primeStatistic χ X f) atTop (𝓝 (zeroStatistic χ f)) :=
  zeroCountingMeasure_from_primePowers_of_explicitFormula_and_zeroCounts hAHVR χ hp
    hFormula (characterDyadicZeroCount_of_ahvr hAHVR χ hp) f

end AHVR
