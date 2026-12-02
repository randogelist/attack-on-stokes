import Emperor.Index
import SingularClosure.SobolevSmoothRealization

/-! Direct reconstruction by an absolutely convergent series indexed by positive rational units. -/

set_option autoImplicit false

open SingularClosure
open scoped BigOperators

namespace Emperor

noncomputable section

/-- Every weighted absolute sum of the evaluated arithmetic harmonics converges.
The character has modulus one, uniformly in the physical point. -/
theorem arithmeticHarmonics_weighted_summable (b : ArithmeticCoeff)
    (hr : ArithmeticRapid b) (m : ℕ) (i : Fin 3) (x : Vec) :
    Summable (fun g : PrimeIndex => weight (valuation g) ^ m *
      ‖b g i * fourierCharacter (valuation g) x‖) := by
  simpa only [norm_mul, fourierCharacter_norm, mul_one] using hr m i

theorem arithmeticHarmonics_summable (b : ArithmeticCoeff)
    (hr : ArithmeticRapid b) (i : Fin 3) (x : Vec) :
    Summable (fun g : PrimeIndex => b g i * fourierCharacter (valuation g) x) := by
  apply Summable.of_norm
  simpa only [pow_zero, one_mul] using arithmeticHarmonics_weighted_summable b hr 0 i x

/-- The reality relation makes the complex arithmetic series equal to the actual
real physical component after embedding it in the complex numbers. -/
theorem arithmeticHarmonics_tsum (b : ArithmeticCoeff) (hreal : ArithmeticReality b)
    (i : Fin 3) (x : Vec) :
    (∑' g : PrimeIndex, b g i * fourierCharacter (valuation g) x) =
      ((smoothFourierSynthesis (toFourier b) x i : ℝ) : ℂ) := by
  have hc : SpectralReality (toFourier b) :=
    (arithmeticReality_iff (toFourier b)).mp (by simpa only [toArithmetic_toFourier] using hreal)
  calc
    _ = ∑' k : Freq, b (toPrime k) i * fourierCharacter (valuation (toPrime k)) x :=
      (toPrime.tsum_eq (fun g : PrimeIndex => b g i * fourierCharacter (valuation g) x)).symm
    _ = scalarFourierSeries (fun k => toFourier b k i) x := by
      unfold scalarFourierSeries
      apply tsum_congr
      intro k
      simp only [valuation_toPrime, toFourier, mul_comm]
    _ = _ := scalarFourierSeries_eq_smoothFourierSynthesis_component (toFourier b) hc i x

/-- Finite subsums converge to the actual physical field component. -/
theorem arithmeticHarmonics_hasSum (b : ArithmeticCoeff) (hr : ArithmeticRapid b)
    (hreal : ArithmeticReality b) (i : Fin 3) (x : Vec) :
    HasSum (fun g : PrimeIndex => b g i * fourierCharacter (valuation g) x)
      ((smoothFourierSynthesis (toFourier b) x i : ℝ) : ℂ) := by
  rw [← arithmeticHarmonics_tsum b hreal i x]
  exact (arithmeticHarmonics_summable b hr i x).hasSum

end

end Emperor
