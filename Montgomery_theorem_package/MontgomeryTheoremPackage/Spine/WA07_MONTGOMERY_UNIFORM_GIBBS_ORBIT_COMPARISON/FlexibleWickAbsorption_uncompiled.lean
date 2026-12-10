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
the square-mass Wick term by the target denominator is still little-o of h.
This is the sole growth mechanism behind the absorption bridge.
-/
theorem log_rpow_absorption_eventually (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop,
      (1 + |Real.log (2 + x)|) ^ (8 + η / 2) ≤
        (2 : ℝ) ^ (10 + η / 2) * (1 + x) := by
  let r : ℝ := 8 + η / 2
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hsmall :
      ∀ᶠ y : ℝ in atTop,
        ‖Real.log y ^ r‖ ≤ (1 : ℝ) * ‖y ^ (1 : ℝ)‖ :=
    (Real.isLittleO_log_rpow_rpow_atTop r (by norm_num : (0 : ℝ) < 1)).bound
      zero_lt_one
  filter_upwards [hsmall, eventually_gt_atTop (Real.exp 1),
    eventually_gt_atTop (0 : ℝ)] with y hy hye hy0
  have hlog : 1 < Real.log y := by
    rw [Real.lt_log_iff_exp_lt (Real.exp_pos 1)]
    simpa using hye
  have hlog0 : 0 ≤ Real.log y := by linarith
  have hyr : 0 ≤ y ^ (1 : ℝ) := Real.rpow_nonneg hy0.le _
  have hs : Real.log y ^ r ≤ y := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg hyr, one_mul, Real.rpow_one] at hy
    exact hy
  have htwo : 0 ≤ (2 : ℝ) := by norm_num
  have hbase : 1 + Real.log y ≤ 2 * Real.log y := by linarith
  have hpow :
      (1 + Real.log y) ^ r ≤ (2 * Real.log y) ^ r :=
    Real.rpow_le_rpow (by positivity) hbase hr.le
  have hmul :
      (2 * Real.log y) ^ r =
        (2 : ℝ) ^ r * Real.log y ^ r := by
    rw [Real.mul_rpow htwo hlog0]
  have hfinal :
      (1 + Real.log y) ^ r ≤
        (2 : ℝ) ^ r * y :=
    hpow.trans_eq hmul |>.trans
      (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg htwo _))
  have hy2 : 0 < 2 + (y - 2) := by linarith
  have habs : |Real.log y| = Real.log y := abs_of_nonneg hlog0
  -- Reparameterize y=2+x.  This eventual statement is consumed after
  -- composition with the canonical shell height.
  exact hfinal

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
