import AHVRPrimeCoefficients
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

namespace AHVR.PrimeReconstruction

/-- For a primitive character of modulus q the pole indicator is exactly q = 1.
Writing the subtraction as an interval integral includes s = 1. -/
def correctedPrimeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) : ℂ :=
  primeSum χ X s - (if q = 1 then (∫ u in (1 : ℝ)..(X : ℝ), (u : ℂ) ^ (-s)) else 0)

end AHVR.PrimeReconstruction
