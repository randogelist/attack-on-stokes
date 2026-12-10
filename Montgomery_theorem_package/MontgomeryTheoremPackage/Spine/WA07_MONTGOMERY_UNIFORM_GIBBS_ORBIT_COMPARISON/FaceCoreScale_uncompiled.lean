import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreClassicalBridge_uncompiled
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
noncomputable section

open Filter

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

theorem faceHeight_ge_two (H : ℕ) :
    (2 : ℝ) ≤ faceHeight H := by
  unfold faceHeight
  positivity

theorem faceHeight_ge_one (H : ℕ) :
    (1 : ℝ) ≤ faceHeight H :=
  (by linarith [faceHeight_ge_two H])

theorem faceLogScale_eq_one_add_log (H : ℕ) :
    faceLogScale H = 1 + Real.log (faceHeight H) := by
  unfold faceLogScale
  rw [abs_of_nonneg (Real.log_nonneg (faceHeight_ge_one H))]

theorem faceHeight_tendsto_atTop :
    Tendsto (fun H : ℕ => faceHeight H) atTop atTop := by
  simpa [faceHeight] using
    (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop)

theorem log_faceHeight_tendsto_atTop :
    Tendsto (fun H : ℕ => Real.log (faceHeight H)) atTop atTop :=
  Real.tendsto_log_atTop.comp faceHeight_tendsto_atTop

theorem faceLogScale_tendsto_atTop :
    Tendsto (fun H : ℕ => faceLogScale H) atTop atTop := by
  have h :=
    tendsto_atTop_add_const_left atTop (1 : ℝ)
      log_faceHeight_tendsto_atTop
  exact h.congr' (Filter.Eventually.of_forall fun H => by
    rw [faceLogScale_eq_one_add_log])

theorem faceLogScale_pos (H : ℕ) :
    0 < faceLogScale H :=
  zero_lt_one.trans_le (faceLogScale_ge_one H)

theorem faceHeight_eq_exp_faceLogScale_sub_one (H : ℕ) :
    faceHeight H =
      Real.exp (faceLogScale H - 1) := by
  rw [faceLogScale_eq_one_add_log]
  simp only [add_sub_cancel_left]
  rw [Real.exp_log (faceHeight_pos H)]

theorem faceCoreHeight_exp_form (H : ℕ) :
    faceCoreHeight H =
      (Real.exp (faceLogScale H) / (faceLogScale H) ^ 3) /
        Real.exp 1 := by
  unfold faceCoreHeight
  rw [faceHeight_eq_exp_faceLogScale_sub_one]
  rw [Real.exp_sub]
  field_simp [Real.exp_ne_zero]
  ring

theorem faceCoreHeight_tendsto_atTop :
    Tendsto (fun H : ℕ => faceCoreHeight H) atTop atTop := by
  have hbase :
      Tendsto
        (fun x : ℝ => (Real.exp x / x ^ 3) / Real.exp 1)
        atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop 3).atTop_div_const (Real.exp_pos 1)
  have hcomp := hbase.comp faceLogScale_tendsto_atTop
  exact hcomp.congr' (Filter.Eventually.of_forall fun H => by
    rw [faceCoreHeight_exp_form])

theorem log_faceCoreHeight (H : ℕ) :
    Real.log (faceCoreHeight H) =
      Real.log (faceHeight H) - 3 * Real.log (faceLogScale H) := by
  unfold faceCoreHeight
  have hT : 0 < faceHeight H := faceHeight_pos H
  have hL : 0 < faceLogScale H := faceLogScale_pos H
  rw [Real.log_div hT.ne' (pow_ne_zero 3 hL.ne')]
  rw [Real.log_pow]
  norm_num

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
