import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreChenCofinalLI_uncompiled
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
The explicit fixed-budget Chen approximation error decreases with the
coefficient budget.
-/
theorem faceChenFixedBudgetError_antitone
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    faceChenFixedBudgetError N ≤ faceChenFixedBudgetError M := by
  let aM : ℝ := Real.pi / (2 * ((M : ℝ) + 1))
  let aN : ℝ := Real.pi / (2 * ((N : ℝ) + 1))
  have hdenM : 0 < 2 * ((M : ℝ) + 1) := by positivity
  have hdenN : 0 < 2 * ((N : ℝ) + 1) := by positivity
  have hMNreal : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have ha : aN ≤ aM := by
    dsimp [aN, aM]
    apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) hdenM
    nlinarith
  have haN0 : 0 ≤ aN := by
    dsimp [aN]
    positivity
  have haM0 : 0 ≤ aM := by
    dsimp [aM]
    positivity
  have haMpi2 : aM ≤ Real.pi / 2 := by
    dsimp [aM]
    have hden : (2 : ℝ) ≤ 2 * ((M : ℝ) + 1) := by positivity
    have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    rw [div_le_div_iff₀ hdenM (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hsin :
      Real.sin aN ≤ Real.sin aM :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ aN)
      haMpi2 ha
  have hsinN0 :
      0 ≤ Real.sin aN :=
    Real.sin_nonneg_of_nonneg_of_le_pi haN0
      (ha.trans haMpi2 |>.trans (by linarith [Real.pi_pos]))
  have hsinM0 :
      0 ≤ Real.sin aM :=
    Real.sin_nonneg_of_nonneg_of_le_pi haM0
      (haMpi2.trans (by linarith [Real.pi_pos]))
  have hsq :
      (Real.sin aN) ^ 2 ≤ (Real.sin aM) ^ 2 :=
    pow_le_pow_left₀ hsinN0 hsin 2
  unfold faceChenFixedBudgetError
  dsimp [aN, aM] at hsq
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- The support predicate needed by the cofinal Chen receiver is theoremic. -/
theorem chenFixedBudgetErrorAntitone :
    ChenFixedBudgetErrorAntitone := by
  intro M N hM hMN
  exact faceChenFixedBudgetError_antitone hM hMN

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
