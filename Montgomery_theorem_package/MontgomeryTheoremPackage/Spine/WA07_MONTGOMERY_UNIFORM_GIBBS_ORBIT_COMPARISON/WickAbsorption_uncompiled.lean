import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.HighShellPairSumEnergy_uncompiled
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- The dyadic shell height is nonnegative. -/
theorem upperShellHeight_nonneg (Y shell : ℕ) :
    0 ≤ upperShellHeight Y shell := by
  unfold upperShellHeight upperBlockY
  exact mul_nonneg (by positivity)
    (Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ Y + 2 by omega)))

/--
Explicit universal logarithmic absorption:
  (1 + |log(2+h)|)^9 <= 2*10^9*(1+h)
for every canonical shell height h.
-/
theorem upperFourthLogWeight_pow_nine_le
    (Y shell : ℕ) :
    (upperFourthLogWeight Y shell) ^ 9 ≤
      (2 * (10 : ℝ) ^ 9) * (1 + upperShellHeight Y shell) := by
  let h := upperShellHeight Y shell
  let x : ℝ := 2 + h
  have hh : 0 ≤ h := by
    dsimp [h]
    exact upperShellHeight_nonneg Y shell
  have hx2 : (2 : ℝ) ≤ x := by dsimp [x]; linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog :
      Real.log x ≤ 9 * x ^ (1 / 9 : ℝ) := by
    have h :=
      Real.log_le_rpow_div (x := x) (ε := (1 / 9 : ℝ)) hx0 (by norm_num)
    norm_num at h ⊢
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hrpow1 : 1 ≤ x ^ (1 / 9 : ℝ) := by
    exact Real.one_le_rpow hx1 (by norm_num)
  have hbase :
      1 + Real.log x ≤ 10 * x ^ (1 / 9 : ℝ) := by
    nlinarith
  have hpow :
      (x ^ (1 / 9 : ℝ)) ^ 9 = x := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hx0]
    norm_num
    rw [Real.rpow_one]
  have hnonL : 0 ≤ 1 + Real.log x := by linarith
  have hnonR : 0 ≤ 10 * x ^ (1 / 9 : ℝ) := by positivity
  have hp9 :
      (1 + Real.log x) ^ 9 ≤
        (10 * x ^ (1 / 9 : ℝ)) ^ 9 :=
    pow_le_pow_left₀ hnonL hbase 9
  have hxlin : x ≤ 2 * (1 + h) := by
    dsimp [x]
    linarith
  unfold upperFourthLogWeight
  have habs :
      |Real.log (2 + upperShellHeight Y shell)| =
        Real.log (2 + upperShellHeight Y shell) := by
    rw [abs_of_nonneg]
    exact Real.log_nonneg (by
      have := upperShellHeight_nonneg Y shell
      linarith)
  rw [habs]
  change (1 + Real.log x) ^ 9 ≤ (2 * (10 : ℝ) ^ 9) * (1 + h)
  calc
    (1 + Real.log x) ^ 9
      ≤ (10 * x ^ (1 / 9 : ℝ)) ^ 9 := hp9
    _ = (10 : ℝ) ^ 9 * x := by
      rw [mul_pow, hpow]
    _ ≤ (10 : ℝ) ^ 9 * (2 * (1 + h)) :=
      mul_le_mul_of_nonneg_left hxlin (by positivity)
    _ = (2 * (10 : ℝ) ^ 9) * (1 + h) := by ring

/-- Explicit pair-Wick absorption; no asymptotic input remains. -/
theorem criticalHighShellPairWickAbsorption :
    CriticalHighShellPairWickAbsorption := by
  intro C hC
  let D : ℝ := (5 / 4 : ℝ) * C ^ 2 * (2 * (10 : ℝ) ^ 9)
  refine ⟨D, by dsimp [D]; positivity, 0, ?_⟩
  intro Y shell _hY _hActive
  let h := upperShellHeight Y shell
  let L := upperFourthLogWeight Y shell
  have hh : 0 < 1 + h := by
    dsimp [h]
    have := upperShellHeight_nonneg Y shell
    linarith
  have hL : 0 < L := by
    dsimp [L]
    exact upperFourthLogWeight_pos Y shell
  have hL9 := upperFourthLogWeight_pow_nine_le Y shell
  change
    (5 / 4 : ℝ) * (C * L ^ 2 / (1 + h)) ^ 2 ≤
      D / ((1 + h) * L ^ 5)
  rw [div_le_div_iff₀ (mul_pos hh (pow_pos hL 5))]
  dsimp [D]
  field_simp [hh.ne']
  nlinarith [hL9, sq_nonneg C, pow_pos hL 9]

/-- The analogous real-sine Wick absorption is also theoremic. -/
theorem criticalHighShellWickAbsorption :
    CriticalHighShellWickAbsorption := by
  intro C hC
  let D : ℝ := (3 / 4 : ℝ) * C ^ 2 * (2 * (10 : ℝ) ^ 9)
  refine ⟨D, by dsimp [D]; positivity, 0, ?_⟩
  intro Y shell _hY _hActive
  let h := upperShellHeight Y shell
  let L := upperFourthLogWeight Y shell
  have hh : 0 < 1 + h := by
    dsimp [h]
    have := upperShellHeight_nonneg Y shell
    linarith
  have hL : 0 < L := by
    dsimp [L]
    exact upperFourthLogWeight_pos Y shell
  have hL9 := upperFourthLogWeight_pow_nine_le Y shell
  change
    (3 / 4 : ℝ) * (C * L ^ 2 / (1 + h)) ^ 2 ≤
      D / ((1 + h) * L ^ 5)
  rw [div_le_div_iff₀ (mul_pos hh (pow_pos hL 5))]
  dsimp [D]
  field_simp [hh.ne']
  nlinarith [hL9, sq_nonneg C, pow_pos hL 9]

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
