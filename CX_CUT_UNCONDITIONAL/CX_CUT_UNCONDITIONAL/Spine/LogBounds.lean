import Mathlib

/-! Two tangents for the logarithm suffice for the finite overlap with E07. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction

def logFactor (x : ℝ) : ℝ :=
  (22/5 : ℝ) * (Real.log (x / (2 * Real.log x)) + (3/2 : ℝ) / Real.log x)

private theorem log_lower_100 (x : ℝ) (hx : 100 ≤ x) : 9/2 ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2^6 / 100 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  have mono := Real.log_le_log (by norm_num : (0 : ℝ) < 100) hx
  push_cast at h
  linarith only [h, mono, Real.log_two_gt_d9]

private theorem factor_tangent (x : ℝ) (hx : 100 ≤ x) :
    logFactor x ≤ (22/5 : ℝ) * (x / 144 - 1 + 4 * (694/1000) + 1/3) := by
  have pos : 0 < x := by linarith only [hx]
  have low := log_lower_100 x hx
  have lp : 0 < Real.log x := by linarith only [low]
  have hrec : (3/2 : ℝ) / Real.log x ≤ 1/3 := by
    apply (div_le_iff₀ lp).mpr
    linarith only [low]
  have hrat : x / (2 * Real.log x) ≤ x / 9 :=
    div_le_div_of_nonneg_left pos.le (by norm_num) (by linarith only [low])
  have tangent := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < (x / (2 * Real.log x)) / 2^4 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at tangent
  push_cast at tangent
  unfold logFactor
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith only [hrec, hrat, tangent, Real.log_two_lt_d9]

theorem logFactor_130 (x : ℝ) (lo : 100 ≤ x) (hi : x ≤ 130) :
    logFactor x ≤ 133/10 := by
  linarith only [factor_tangent x lo, hi]

theorem logFactor_144 (x : ℝ) (lo : 100 ≤ x) (hi : x ≤ 144) :
    logFactor x ≤ 14 := by
  linarith only [factor_tangent x lo, hi]

end CutConstruction
end
