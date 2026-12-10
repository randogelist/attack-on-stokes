import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenBoundedLI_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreClassicalBridge_uncompiled
import Mathlib.Analysis.Real.Pi.Bounds

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Every bounded core zero-linear form has the elementary absolute bound
  |sum k_gamma gamma| <= N * M * U.
-/
theorem faceCoreLinearForm_abs_le_card_mul_budget_mul_height
    {H M : ℕ}
    {k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ}
    (hk : FaceCoreModeWithinFixedBudget M k) :
    |faceCoreLinearForm H k| ≤
      (criticalZeroCoordinateCount (faceCoreHeight H) : ℝ) *
        (M : ℝ) * faceCoreHeight H := by
  unfold faceCoreLinearForm
  calc
    |∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        (k s : ℝ) * s.1.im|
      ≤
      ∑ s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        |(k s : ℝ) * s.1.im| := by
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤
      ∑ _s : ZetaCriticalZeroUpToHeight (faceCoreHeight H),
        (M : ℝ) * faceCoreHeight H := by
          apply Finset.sum_le_sum
          intro s _
          have hkNat := hk s
          have hkReal :
              |(k s : ℝ)| ≤ (M : ℝ) := by
            exact_mod_cast hkNat
          have him0 : 0 ≤ s.1.im := s.property.2.2.1.le
          have himU : s.1.im ≤ faceCoreHeight H :=
            s.property.2.2.2
          rw [abs_mul, abs_of_nonneg him0]
          exact mul_le_mul hkReal himU
            (abs_nonneg (k s : ℝ)) (by positivity)
    _ =
      (criticalZeroCoordinateCount (faceCoreHeight H) : ℝ) *
        (M : ℝ) * faceCoreHeight H := by
          rw [Finset.sum_const, Finset.card_univ]
          simp [criticalZeroCoordinateCount, nsmul_eq_mul]
          ring

/--
Chen's project rescaling puts every fixed-budget core linear form strictly
inside the nearest-integer fundamental interval.
-/
theorem faceCoreChenScale_mul_linearForm_abs_lt_half
    {H M : ℕ}
    {k : ZetaCriticalZeroUpToHeight (faceCoreHeight H) → ℤ}
    (hk : FaceCoreModeWithinFixedBudget M k) :
    faceCoreChenScale M H * |faceCoreLinearForm H k| < (1 / 2 : ℝ) := by
  have hform :=
    faceCoreLinearForm_abs_le_card_mul_budget_mul_height hk
  let D : ℝ :=
    criticalZeroCoordinateCount (faceCoreHeight H)
  let U : ℝ := faceCoreHeight H
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hU0 : 0 < U := by
    dsimp [U]
    exact faceCoreHeight_pos H
  have hM0 : 0 ≤ (M : ℝ) := by positivity
  have hden :
      0 <
        16 * Real.pi * ((M : ℝ) + 1) *
          (D + 1) * (U + 1) := by
    positivity
  have hratio :
      faceCoreChenScale M H * |faceCoreLinearForm H k| ≤
        (D * (M : ℝ) * U) /
          (16 * Real.pi * ((M : ℝ) + 1) *
            (D + 1) * (U + 1)) := by
    unfold faceCoreChenScale
    dsimp [D, U] at hform ⊢
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hform hden.le
  have hfrac :
      (D * (M : ℝ) * U) /
          (((M : ℝ) + 1) * (D + 1) * (U + 1)) ≤ 1 := by
    have hMle : (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
    have hDle : D ≤ D + 1 := by linarith
    have hUle : U ≤ U + 1 := by linarith
    have hnum :
        D * (M : ℝ) * U ≤
          ((M : ℝ) + 1) * (D + 1) * (U + 1) := by
      nlinarith [mul_nonneg hD0 hM0,
        mul_nonneg (add_nonneg hM0 (by norm_num))
          (add_nonneg hD0 (by norm_num))]
    exact (div_le_one (by positivity)).2 hnum
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hbound :
      (D * (M : ℝ) * U) /
          (16 * Real.pi * ((M : ℝ) + 1) *
            (D + 1) * (U + 1))
        ≤ 1 / (16 * Real.pi) := by
    have hrest :
        0 < ((M : ℝ) + 1) * (D + 1) * (U + 1) := by
      positivity
    calc
      _ =
        (1 / (16 * Real.pi)) *
          ((D * (M : ℝ) * U) /
            (((M : ℝ) + 1) * (D + 1) * (U + 1))) := by
              field_simp [Real.pi_ne_zero, hrest.ne']
              ring
      _ ≤ (1 / (16 * Real.pi)) * 1 := by
        exact mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 1 / (16 * Real.pi) := by ring
  have hsmall : (1 / (16 * Real.pi) : ℝ) < 1 / 2 := by
    have hp := Real.pi_gt_three
    have h16pi : (2 : ℝ) < 16 * Real.pi := by nlinarith
    exact (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) h16pi)
  exact hratio.trans_lt (hbound.trans_lt hsmall)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
