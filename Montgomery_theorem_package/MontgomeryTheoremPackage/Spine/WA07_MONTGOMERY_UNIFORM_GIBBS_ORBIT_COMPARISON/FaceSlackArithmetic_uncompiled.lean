import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Exact ELI epsilon used for one fixed WA07 face slack. -/
def faceELIEpsilon (slack : ℕ) : ℝ :=
  1 / (2 * ((slack : ℝ) + 2))

theorem faceELIEpsilon_pos (slack : ℕ) :
    0 < faceELIEpsilon slack := by
  unfold faceELIEpsilon
  positivity

theorem faceELIEpsilon_lt_one (slack : ℕ) :
    faceELIEpsilon slack < 1 := by
  unfold faceELIEpsilon
  have hs : (0 : ℝ) ≤ slack := by positivity
  have hden : 2 < 2 * ((slack : ℝ) + 2) := by linarith
  exact (div_lt_one (by positivity)).2 (by linarith)

/--
The WA07 critical-time exponent leaves strict room for Lamzouri's
T <= (log X)^(1-epsilon) MGF window.
-/
theorem faceTimeExponent_mul_one_sub_epsilon_gt_one (slack : ℕ) :
    1 < faceTimeExponent slack * (1 - faceELIEpsilon slack) := by
  unfold faceTimeExponent faceELIEpsilon
  have ha : 0 < (slack : ℝ) + 1 := by positivity
  have hb : 0 < (slack : ℝ) + 2 := by positivity
  field_simp [ha.ne', hb.ne']
  nlinarith

/-- Exact exponent margin above one. -/
def faceELIExponentMargin (slack : ℕ) : ℝ :=
  faceTimeExponent slack * (1 - faceELIEpsilon slack) - 1

theorem faceELIExponentMargin_pos (slack : ℕ) :
    0 < faceELIExponentMargin slack := by
  unfold faceELIExponentMargin
  linarith [faceTimeExponent_mul_one_sub_epsilon_gt_one slack]

/--
For T>1, the exact slack schedule places T strictly below
(log X)^(1-epsilon), with log X = T^(faceTimeExponent slack).
-/
theorem faceHeight_lt_slack_mgf_cutoff
    (slack : ℕ) {T : ℝ} (hT : 1 < T) :
    T < Real.rpow (Real.rpow T (faceTimeExponent slack))
      (1 - faceELIEpsilon slack) := by
  rw [← Real.rpow_mul (le_of_lt (lt_trans zero_lt_one hT))]
  have he :
      (1 : ℝ) < faceTimeExponent slack * (1 - faceELIEpsilon slack) :=
    faceTimeExponent_mul_one_sub_epsilon_gt_one slack
  exact (Real.rpow_lt_rpow_of_exponent_lt hT he)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
