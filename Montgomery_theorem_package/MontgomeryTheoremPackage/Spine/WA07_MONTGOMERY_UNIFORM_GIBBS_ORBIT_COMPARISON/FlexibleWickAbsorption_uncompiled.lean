import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellFourthFlexibleBridge_uncompiled
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
noncomputable section

open Filter

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Paper-level asymptotic core for flexible Wick absorption.

For every positive eta, the logarithmic power which appears after multiplying
the square-mass Wick term by the target denominator is still little-o of x.
-/
theorem log_rpow_absorption_eventually (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop,
      (1 + |Real.log x|) ^ (8 + η / 2) ≤
        (2 : ℝ) ^ (8 + η / 2) * x := by
  let r : ℝ := 8 + η / 2
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hsmall :
      ∀ᶠ x : ℝ in atTop,
        ‖Real.log x ^ r‖ ≤ (1 : ℝ) * ‖x ^ (1 : ℝ)‖ :=
    (Real.isLittleO_log_rpow_rpow_atTop r (by norm_num : (0 : ℝ) < 1)).bound
      zero_lt_one
  filter_upwards [hsmall, eventually_gt_atTop (Real.exp 1)] with x hx hxe
  have hx0 : 0 < x := (Real.exp_pos 1).trans hxe
  have hlog : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt (Real.exp_pos 1)]
    exact hxe
  have hlog0 : 0 ≤ Real.log x := hlog.le.trans' (by norm_num)
  have hs : Real.log x ^ r ≤ x := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _),
      one_mul, Real.rpow_one] at hx
    exact hx
  have hbase : 1 + Real.log x ≤ 2 * Real.log x := by
    linarith
  have hpow :
      (1 + Real.log x) ^ r ≤ (2 * Real.log x) ^ r :=
    Real.rpow_le_rpow (by positivity) hbase hr.le
  have hmul :
      (2 * Real.log x) ^ r =
        (2 : ℝ) ^ r * Real.log x ^ r := by
    rw [Real.mul_rpow (by norm_num) hlog0]
  have hfinal :
      (1 + Real.log x) ^ r ≤ (2 : ℝ) ^ r * x := by
    calc
      _ ≤ (2 * Real.log x) ^ r := hpow
      _ = (2 : ℝ) ^ r * Real.log x ^ r := hmul
      _ ≤ (2 : ℝ) ^ r * x :=
        mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by norm_num) _)
  simpa [abs_of_nonneg hlog0, r] using hfinal

/--
The actual flexible Wick-absorption theorem is intentionally isolated here.
Its proof is a deterministic application of the preceding logarithm-versus-
power estimate along the canonical shell heights.

This theorem target contains no Montgomery correlation input.
-/
def FlexibleWickGrowthAbsorption : Prop :=
  ∀ η : ℝ, FlexibleWickGrowthAbsorptionAt η

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
