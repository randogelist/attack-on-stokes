import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeLowerReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreScale_uncompiled
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Filter.AtTopBot.Field

set_option autoImplicit false
noncomputable section

open Filter Set

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Exact square-root identity at exponential arguments. -/
theorem sqrt_exp_eq_exp_half (t : ℝ) :
    Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos t),
    Real.log_exp]
  congr 1
  ring

/-- The actual prime-error log-time normalization is exact. -/
theorem actualPrimeNormalization :
    ActualPrimeNormalization := by
  intro t _ht
  unfold normalizedPrimeError tripleLogScale actualLogPrimeError
  rw [sqrt_exp_eq_exp_half, Real.log_exp]
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  ring

/-- Every fixed-slack face block escapes to positive infinity. -/
theorem faceBlockY_tendsto_atTop (slack : ℕ) :
    Tendsto (fun H : ℕ => faceBlockY slack H) atTop atTop := by
  unfold faceBlockY
  apply Real.tendsto_exp_atTop.comp
  exact
    (Real.tendsto_rpow_atTop
      (lt_trans zero_lt_one (faceTimeExponent_gt_one slack))).comp
      faceHeight_tendsto_atTop

/-- Active face-block times are eventually (in fact uniformly) at least one. -/
theorem faceBlockTimeLower :
    FaceBlockTimeLower := by
  intro slack H t _hactive ht
  rw [uIoo_of_lt (positiveFaceRequest slack H).left_lt_right] at ht
  have hbase : 1 ≤ faceHeight H := faceHeight_ge_one H
  have hexpnonneg : 0 ≤ faceTimeExponent slack := by
    linarith [faceTimeExponent_gt_one slack]
  have hrpow :
      1 ≤ Real.rpow (faceHeight H) (faceTimeExponent slack) :=
    Real.one_le_rpow hbase hexpnonneg
  have hY :
      2 < faceBlockY slack H := by
    unfold faceBlockY
    have hmono :
        Real.exp 1 ≤
          Real.exp (Real.rpow (faceHeight H) (faceTimeExponent slack)) :=
      Real.exp_le_exp.mpr hrpow
    exact Real.exp_one_gt_two.trans_le hmono
  have hleft : 1 < (positiveFaceRequest slack H).left := by
    change 1 < faceBlockY slack H - 1
    linarith
  exact le_of_lt (hleft.trans ht.1)

/--
The lower edge of every fixed-slack face block, divided by two, tends to
infinity.
-/
theorem faceBlockHalfLower_tendsto_atTop (slack : ℕ) :
    Tendsto
      (fun H : ℕ => (faceBlockY slack H - 1) / 2)
      atTop atTop := by
  have hsub :
      Tendsto (fun H : ℕ => faceBlockY slack H - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ)
        (faceBlockY_tendsto_atTop slack))
  exact hsub.atTop_div_const (by norm_num)

/-- Critical face blocks produce prime-scale points cofinally. -/
theorem faceBlockPrimeCofinality :
    FaceBlockPrimeCofinality := by
  intro slack X
  have hexp :
      Tendsto
        (fun H : ℕ =>
          Real.exp ((faceBlockY slack H - 1) / 2))
        atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (faceBlockHalfLower_tendsto_atTop slack)
  have hev :
      ∀ᶠ H : ℕ in atTop,
        X ≤ Real.exp ((faceBlockY slack H - 1) / 2) :=
    hexp.eventually (eventually_ge_atTop X)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, ?_⟩
  intro H hH t r ht hr
  have hbase := hN H hH
  rw [uIoo_of_lt (positiveFaceRequest slack H).left_lt_right] at ht
  have hleft :
      (faceBlockY slack H - 1) / 2 < t / 2 := by
    change faceBlockY slack H - 1 < t at ht
    linarith
  have hrbase :
      (faceBlockY slack H - 1) / 2 ≤ r := by
    linarith
  exact hbase.trans
    (Real.exp_le_exp.mpr hrbase)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
