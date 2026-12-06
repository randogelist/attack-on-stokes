import Intermediate.FrontierMobius
import Intermediate.Bridge11

/-! Concrete bridge from the project's cubic witnesses to the HVR affine
readout. This is a prepared source candidate, not native result evidence.
It asserts a scalar readout identity; the operator realization is separate. -/

namespace IrrationalityOperator.Intermediate

/-- Every existing cubic value has an irrational affine HVR readout. -/
theorem FB_cubic_hvr_readout_irrational (b : ℕ) (hb : 2 ≤ b) :
    Irrational ((3 : ℝ) / 4 + cubicValue b / 16) := by
  have hi : Irrational (cubicValue b + (12 : ℝ)) := by
    simpa using (B10_cubic_irrational b hb).add_intCast (12 : ℤ)
  have hd : Irrational ((cubicValue b + (12 : ℝ)) / (16 : ℝ)) := by
    simpa using hi.div_intCast (m := (16 : ℤ)) (by norm_num)
  have heq : (3 : ℝ) / 4 + cubicValue b / 16 =
      (cubicValue b + (12 : ℝ)) / (16 : ℝ) := by ring
  rw [heq]
  exact hd

/-- The transformed integer witnesses retain the all-index cubic bound. -/
theorem FB_cubic_hvr_readout_witness (b n : ℕ) (hb : 2 ≤ b) :
    0 < ((16 * cubicDenominator b n : ℤ) : ℝ) *
        ((3 : ℝ) / 4 + cubicValue b / 16) -
          ((12 * cubicDenominator b n + cubicNumerator b n : ℤ) : ℝ) ∧
      ((16 * cubicDenominator b n : ℤ) : ℝ) *
        ((3 : ℝ) / 4 + cubicValue b / 16) -
          ((12 * cubicDenominator b n + cubicNumerator b n : ℤ) : ℝ)
        ≤ 3 / ((b : ℝ)^(3^n))^2 := by
  simpa only [FM_hvr_affine_residual] using
    B11_cubic_integer_witness b n hb

/-- This endpoint packages the preserved irrationality and explicit stream. -/
theorem FB_cubic_hvr_readout (b : ℕ) (hb : 2 ≤ b) :
    Irrational ((3 : ℝ) / 4 + cubicValue b / 16) ∧
      ∀ n : ℕ,
        0 < ((16 * cubicDenominator b n : ℤ) : ℝ) *
          ((3 : ℝ) / 4 + cubicValue b / 16) -
            ((12 * cubicDenominator b n + cubicNumerator b n : ℤ) : ℝ) ∧
        ((16 * cubicDenominator b n : ℤ) : ℝ) *
          ((3 : ℝ) / 4 + cubicValue b / 16) -
            ((12 * cubicDenominator b n + cubicNumerator b n : ℤ) : ℝ)
          ≤ 3 / ((b : ℝ)^(3^n))^2 := by
  exact ⟨FB_cubic_hvr_readout_irrational b hb,
    fun n => FB_cubic_hvr_readout_witness b n hb⟩

end IrrationalityOperator.Intermediate

