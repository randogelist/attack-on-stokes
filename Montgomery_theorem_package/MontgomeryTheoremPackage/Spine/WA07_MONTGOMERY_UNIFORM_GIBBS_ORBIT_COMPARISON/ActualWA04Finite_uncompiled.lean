import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualWA04Adapter_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Finite triangle inequality for the actual low-zero sine numerator. -/
theorem actualLowZeroSineNumerator_abs_le_mass
    (x : ℝ) :
    |actualLowZeroSineNumerator x| ≤
      criticalReciprocalMass (actualLowZeroHeight x) := by
  let T := actualLowZeroHeight x
  have hterm :
      ∀ s : ZetaCriticalZeroUpToHeight T,
        |(analyticOrderNatAt riemannZeta s.1 : ℝ) *
            Real.sin (s.1.im * Real.log x) / s.1.im|
          ≤
        (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im := by
    intro s
    have hγ : 0 < s.1.im := s.property.2.2.1
    have hm :
        0 ≤ (analyticOrderNatAt riemannZeta s.1 : ℝ) := by positivity
    rw [abs_div, abs_mul, abs_of_nonneg hm, abs_of_pos hγ]
    have hs := Real.abs_sin_le_one (s.1.im * Real.log x)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hm) hγ.le
  unfold actualLowZeroSineNumerator criticalReciprocalMass
  dsimp [T]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |∑ s : ZetaCriticalZeroUpToHeight (actualLowZeroHeight x),
        (analyticOrderNatAt riemannZeta s.1 : ℝ) *
          Real.sin (s.1.im * Real.log x) / s.1.im|
      ≤
    2 * ∑ s : ZetaCriticalZeroUpToHeight (actualLowZeroHeight x),
        |(analyticOrderNatAt riemannZeta s.1 : ℝ) *
          Real.sin (s.1.im * Real.log x) / s.1.im| := by
          exact mul_le_mul_of_nonneg_left
            (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤
    2 * ∑ s : ZetaCriticalZeroUpToHeight (actualLowZeroHeight x),
        (analyticOrderNatAt riemannZeta s.1 : ℝ) / s.1.im := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun s _ => hterm s) (by norm_num)

/-- The literal low-zero block is bounded by its reciprocal-mass envelope. -/
theorem actualLowZeroBlockBound :
    ActualLowZeroBlockBound := by
  intro x
  let d := actualTripleLogSquare x
  have hd0 : 0 ≤ d := by
    dsimp [d, actualTripleLogSquare]
    positivity
  by_cases hd : d = 0
  · simp [actualLowZeroBlock, actualLowZeroAmplitude, d, hd]
  · have hdp : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
    have hmassnon :
        0 ≤ criticalReciprocalMass (actualLowZeroHeight x) := by
      unfold criticalReciprocalMass
      positivity
    have hnum := actualLowZeroSineNumerator_abs_le_mass x
    have hdiv :
        |actualLowZeroBlock x| ≤ actualLowZeroAmplitude x := by
      unfold actualLowZeroBlock actualLowZeroAmplitude
      rw [abs_div, abs_of_pos hdp]
      exact div_le_div_of_nonneg_right hnum hdp.le
    exact (abs_le.mp hdiv)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
