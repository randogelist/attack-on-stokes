import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePairs

/-!
# The BKQR pair kernel on the additive circle

The paper indexes the kernel by `n + 1`. Its exponent in this file is `n`.
The norm of a class modulo one is its distance to the nearest integer.
On the centered fundamental interval this is simply the absolute value.
-/

noncomputable section

open MeasureTheory

namespace BKQ

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The continuous observable for the difference between two prime phases. -/
def circleKernel (n : ℕ) : C(AddCircle (1 : ℝ), ℂ) where
  toFun z := (((1 - 2 * ‖z‖) ^ n : ℝ) : ℂ)
  continuous_toFun := by fun_prop

theorem circleKernel_apply (n : ℕ) (x : ℝ) :
    circleKernel n (x : AddCircle (1 : ℝ)) = (pairKernel n x : ℂ) := by
  change (((1 - 2 * ‖(x : AddCircle (1 : ℝ))‖) ^ n : ℝ) : ℂ) = _
  simp only [AddCircle.norm_eq, inv_one, one_mul, mul_one, pairKernel]

/-- Reflect the negative half, then substitute `t = 1 - 2*x` on the positive half. -/
private theorem tent_integral (n : ℕ) :
    (∫ x in -(1 / 2 : ℝ)..(1 / 2 : ℝ), (1 - 2 * |x|) ^ n) =
      1 / ((n : ℝ) + 1) := by
  let f : ℝ → ℝ := fun x => (1 - 2 * |x|) ^ n
  have hf : Continuous f := by unfold f; fun_prop
  have hneg : (∫ x in -(1 / 2 : ℝ)..0, f x) = ∫ x in (0 : ℝ)..1 / 2, f x := by
    simpa only [neg_zero, f, abs_neg] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := 1 / 2) f).symm
  have hpos : (∫ x in (0 : ℝ)..1 / 2, f x) =
      ∫ x in (0 : ℝ)..1 / 2, (1 - 2 * x) ^ n := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    simp only [f, abs_of_nonneg hx.1]
  change (∫ x in -(1 / 2 : ℝ)..(1 / 2 : ℝ), f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-(1 / 2)) 0) (hf.intervalIntegrable 0 (1 / 2)),
    hneg, hpos, ← two_mul]
  have hchange := intervalIntegral.smul_integral_comp_sub_mul
    (a := 0) (b := 1 / 2) (fun t : ℝ => t ^ n) 2 1
  rw [smul_eq_mul] at hchange
  rw [hchange]
  rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num,
    show (1 : ℝ) - 2 * 0 = 1 by norm_num, integral_pow]
  simp

/-- The Haar mean of the pair kernel, including the constant kernel at `n = 0`. -/
theorem circleKernel_mean (n : ℕ) :
    (∫ x : AddCircle (1 : ℝ), circleKernel n x ∂AddCircle.haarAddCircle) =
      1 / ((n : ℂ) + 1) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage 1 (-(1 / 2)) (circleKernel n),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  calc
    _ = ∫ x in -(1 / 2 : ℝ)..(1 / 2 : ℝ), (((1 - 2 * |x|) ^ n : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hx
      have hnorm : ‖(x : AddCircle (1 : ℝ))‖ = |x| := by
        apply (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2
        rw [abs_one]
        exact abs_le.mpr hx
      change (((1 - 2 * ‖(x : AddCircle (1 : ℝ))‖) ^ n : ℝ) : ℂ) = _
      rw [hnorm]
    _ = 1 / ((n : ℂ) + 1) := by
      rw [intervalIntegral.integral_ofReal, tent_integral]
      simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_one]

end BKQ

end
