import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandSlope
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Compare

/-!
The arithmetic and spectral series at adjacent anchors are absolutely
summable. The difference multiplies the field coefficients by 1 - n⁻².
No hypothesis about the position of the zeros enters these identities.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open GrandReadout Infrastructure
open GrandReadout.Completed

variable {K : Type} [Field K] [NumberField K] (F : FieldCompletion K)

def archSlope (j : ℕ) : ℝ :=
  (deriv F.object.factor (samplePoint j) / F.object.factor (samplePoint j)).re

def primeSlope (j : ℕ) : ℝ :=
  (LSeries (LSeries.logMul F.object.coeff) (samplePoint j)).re

def degreeAt (j : ℕ) : ℕ := 3 + 2 * j

theorem sample_coe (j : ℕ) : samplePoint j = (degreeAt j : ℂ) := by
  simp [samplePoint, degreeAt]

theorem prime_slope_sum (j : ℕ) :
    HasSum (fun n : ℕ => fieldLambda K n / (n : ℝ) ^ degreeAt j) (primeSlope F j) := by
  have hs := LSeriesSummable_logMul_of_lt_re
    (F.object.abscissa (samplePoint_right j))
  refine (Complex.hasSum_re hs.LSeriesHasSum).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, fieldLambda, LSeries.logMul]
  change fieldLambda K n / (n : ℝ)^degreeAt j =
    (LSeries.term (LSeries.logMul F.object.coeff) (samplePoint j) n).re
  rw [LSeries.term_of_ne_zero hn, sample_coe, Complex.cpow_natCast,
    ← Complex.ofReal_natCast n, ← Complex.ofReal_pow, div_eq_mul_inv, div_eq_mul_inv,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] <;> rfl

theorem adjacent_prime_sum (j : ℕ) :
    HasSum (fun n : ℕ => pairedLambda K n / (n : ℝ) ^ degreeAt j)
      (primeSlope F j - primeSlope F (j+1)) := by
  refine ((prime_slope_sum F j).sub (prime_slope_sum F (j+1))).congr_fun ?_
  intro n
  change pairedLambda K n / (n : ℝ)^degreeAt j =
    fieldLambda K n / (n : ℝ)^degreeAt j - fieldLambda K n / (n : ℝ)^degreeAt (j+1)
  rw [pairedLambda, show degreeAt (j+1) = degreeAt j + 2 by unfold degreeAt; omega,
    pow_add, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

theorem adjacent_slope (j : ℕ) :
    primeSlope F j - primeSlope F (j+1) =
      archSlope F j - archSlope F (j+1) -
      (F.object.completion.full j - F.object.completion.full (j+1)) := by
  rw [F.object.full_eq]
  simp only [Completed.slope, primeSlope, archSlope, Complex.sub_re]
  ring

theorem adjacent_zero_sum (ho : F.object.OrderBound) (j : ℕ) :
    HasSum (fun i => F.object.completion.pole j i - F.object.completion.pole (j+1) i)
      (archSlope F j - archSlope F (j+1) - (primeSlope F j - primeSlope F (j+1))) := by
  have he := (F.object.readings ho).1
  rw [adjacent_slope F j, sub_sub_cancel]
  exact (he j).sub (he (j+1))

end Secondgen.Admission.OddURH.O02Riesz

end
