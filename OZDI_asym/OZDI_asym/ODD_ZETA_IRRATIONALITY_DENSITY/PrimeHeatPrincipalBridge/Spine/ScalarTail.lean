import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.ScalarConstant
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.ScalarIntegral
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith

/-! # The constant coefficient and its truncation error -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open Filter MeasureTheory Set

/-- In the constant coefficient the substitution x = exp y has endpoint N⁴. -/
theorem lag_zero_scalar (N : ℕ) (hN : 0 < N) :
    lag N 0 = 1 + (∫ x in (1 : ℝ)..((N ^ 4 : ℕ) : ℝ), (Int.fract x) ^ 2 / x ^ 2) := by
  have hn : 0 < (N : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hN) 4
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := Real.log ((N : ℝ) ^ 4))
    (f := Real.exp) (f' := Real.exp) (g := fun x : ℝ => (Int.fract x) ^ 2 / x ^ 2)
    Real.continuous_exp.continuousOn (fun x _ => Real.hasDerivAt_exp x)
    (fun x _ => (Real.exp_pos x).le)
  rw [Real.exp_zero, Real.exp_log hn] at hs
  rw [lag, Nat.cast_pow, ← hs]
  apply congrArg (fun z : ℝ => 1 + z)
  apply intervalIntegral.integral_congr
  intro y _
  simp only [Function.comp_apply, fractional, Real.exp_neg]
  field_simp [(Real.exp_pos y).ne'] <;> ring

theorem scalar_finite_tail {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    1 + (∫ x in (1 : ℝ)..(k : ℝ), (Int.fract x) ^ 2 / x ^ 2) ≤
      1 + (∫ x in (1 : ℝ)..(m : ℝ), (Int.fract x) ^ 2 / x ^ 2) + (m : ℝ)⁻¹ := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmk' : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
  have hne : ∀ x ∈ uIcc (m : ℝ) (k : ℝ), x ≠ 0 := by
    rw [uIcc_of_le hmk']
    exact fun _ hx => (hm'.trans_le hx.1).ne'
  have hleft := scalar_intervalIntegrable m hm
  have hright := hleft.symm.trans (scalar_intervalIntegrable k (hm.trans hmk))
  have hi : IntervalIntegrable (fun x : ℝ => 1 / x ^ 2) volume (m : ℝ) (k : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div₀ (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (hne x hx))
  have hd : ∀ x ∈ uIcc (m : ℝ) (k : ℝ),
      HasDerivAt (fun t : ℝ => -t⁻¹) (1 / x ^ 2) x := by
    intro x hx
    refine (hasDerivAt_inv (hne x hx)).neg.congr_deriv ?_
    rw [neg_neg, one_div]
  have hb : (∫ x in (m : ℝ)..(k : ℝ), (Int.fract x) ^ 2 / x ^ 2) ≤
      ∫ x in (m : ℝ)..(k : ℝ), 1 / x ^ 2 := by
    apply intervalIntegral.integral_mono_on hmk' hright hi
    intro x _
    exact div_le_div_of_nonneg_right
      (pow_le_one₀ (Int.fract_nonneg x) (Int.fract_lt_one x).le) (sq_nonneg x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi] at hb
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright]
  have hk : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg k)
  linarith

/-- A bound for the omitted tail in the constant Laguerre coefficient. -/
theorem scalar_lag_tail (N : ℕ) (hN : 0 < N) :
    (N : ℝ) ^ 4 * ((Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) - lag N 0) ≤ 1 := by
  have hm : 1 ≤ N ^ 4 := pow_pos hN 4
  have hc : Real.log (2 * Real.pi) - Real.eulerMascheroniConstant ≤
      lag N 0 + ((N ^ 4 : ℕ) : ℝ)⁻¹ := by
    apply le_of_tendsto scalar_constant_limit
    filter_upwards [eventually_ge_atTop (N ^ 4)] with k hk
    have ht := scalar_finite_tail hm hk
    rw [scalar_integral k (hm.trans hk), ← lag_zero_scalar N hN] at ht
    exact ht
  rw [Nat.cast_pow] at hc
  have hn : 0 < (N : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hN) 4
  calc
    _ ≤ (N : ℝ) ^ 4 * ((N : ℝ) ^ 4)⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith) hn.le
    _ = 1 := mul_inv_cancel₀ hn.ne'

theorem scalar_le_two : Real.log (2 * Real.pi) - Real.eulerMascheroniConstant ≤ 2 := by
  have h := scalar_lag_tail 1 (by decide)
  simp only [lag, Nat.cast_one, one_pow, Real.log_one, intervalIntegral.integral_same,
    add_zero, one_mul] at h
  linarith

end PrimeRadialHeatIsometry.PrincipalBridge

end
