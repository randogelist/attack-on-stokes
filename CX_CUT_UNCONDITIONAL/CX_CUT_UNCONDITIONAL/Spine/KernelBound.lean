import CX_CUT_UNCONDITIONAL.Spine.Kernel
import CX_CUT_UNCONDITIONAL.Spine.AngleBound

/-! Integrating the angular majorant gives an order-independent constant.
The order k contributes only the factor (7/6)^k. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicMoment MeasureTheory

private def czMajor (L t : ℝ) : ℝ :=
  (883/20 : ℝ) * (L * |angleSpeed t| * Real.exp (-(L * angleD t))) + 1/10

private theorem czMajor_cont (L : ℝ) : Continuous (czMajor L) := by
  unfold czMajor
  have hd := angleD_continuous
  have hs := angleSpeed_continuous
  fun_prop

private theorem czMajor_integral (L : ℝ) (hL : 4 ≤ L) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), czMajor L t) ≤ 2 * Real.pi * (71/5) := by
  have hd := angleD_continuous
  have hs := angleSpeed_continuous
  have hc : Continuous (fun t => (883/20 : ℝ) *
      (L * |angleSpeed t| * Real.exp (-(L * angleD t)))) := by fun_prop
  unfold czMajor
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
  linarith only [angle_integral L hL, Real.pi_gt_d2]

private theorem cz_exp_norm (L t : ℝ) :
    ‖czExp L (circleMap 0 rad7 t)‖ = Real.exp (6*L) * Real.exp (-(L * angleD t)) := by
  let z := circleMap 0 rad7 t
  have eq : -(13 * (L : ℂ)) * (z / (1 - z)) = (L : ℂ) * (7 - czS z) := by
    unfold czS
    ring
  change ‖czExp L z‖ = _
  have re : (czS z).re = 1 + angleD t := (cz_geometry t).1
  rw [czExp, Complex.norm_exp, eq, Complex.re_ofReal_mul, Complex.sub_re,
    Complex.re_ofNat, re, ← Real.exp_add]
  congr 1
  ring

private theorem cz_pointwise (L : ℝ) (k : ℕ) (hL : 4 ≤ L) (t : ℝ) :
    ‖deriv (circleMap 0 rad7) t • czKernel L k (circleMap 0 rad7 t)‖ ≤
      ((7/6 : ℝ)^k * Real.exp (6*L)) * czMajor L t := by
  let z := circleMap 0 rad7 t
  have hpos : 0 ≤ L := by linarith only [hL]
  have hr : 0 < rad7 := by norm_num [rad7]
  have inv : (7/6 : ℝ)^k = (rad7^k)⁻¹ := by
    rw [← inv_pow, show rad7⁻¹ = (7/6 : ℝ) by norm_num [rad7]]
  have ha := angle_bound L t ‖czS z * (czS z - 1)‖ hL (cz_geometry t).2
  calc
    _ = ((7/6 : ℝ)^k * Real.exp (6*L)) *
        (L * ‖czS z * (czS z - 1)‖ * Real.exp (-(L * angleD t))) := by
      rw [deriv_circleMap, norm_smul, norm_mul, Complex.norm_I, mul_one, czKernel,
        norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg hpos, cz_exp_norm,
        norm_pow, norm_circleMap_zero, abs_of_pos hr, inv, pow_succ]
      change rad7 * (L * ‖czS z * (czS z - 1)‖ *
        (Real.exp (6*L) * Real.exp (-(L * angleD t))) / (rad7^k * rad7)) = _
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

theorem czValue_bound (L : ℝ) (k : ℕ) (hL : 4 ≤ L) (hk : k ≠ 0) :
    |czValue L k| ≤ ((7/6 : ℝ)^k * Real.exp (6*L)) * (71/5) := by
  let c := (7/6 : ℝ)^k * Real.exp (6*L)
  have hc : 0 < c := by unfold c; positivity
  have hint : ‖∮ z in C(0, rad7), czKernel L k z‖ ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), c * czMajor L t := by
    unfold circleIntegral
    exact intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Filter.Eventually.of_forall (fun t _ => cz_pointwise L k hL t))
      ((continuous_const.mul (czMajor_cont L)).intervalIntegrable _ _)
  have hturn : ‖fullTurn‖ = 2 * Real.pi := by
    rw [fullTurn, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two,
      Complex.norm_of_nonneg Real.pi_nonneg, mul_one]
  rw [kernel_coefficient L k hk, norm_mul, hturn, Complex.norm_real,
    Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hint
  apply le_of_mul_le_mul_left _ Real.two_pi_pos
  exact hint.trans ((mul_le_mul_of_nonneg_left (czMajor_integral L hL) hc.le).trans_eq
    (by unfold c; ring))

theorem filtered_kernel (k p : ℕ) (hk : 100 ≤ k) (hp : k < p) :
    |13 * Real.log (p : ℝ) * (169/42 - 13 * Real.log (p : ℝ) / (k : ℝ)) *
      lag k (13 * Real.log (p : ℝ)) / (p : ℝ)^7| ≤
      (7/6 : ℝ)^k * (22/5) * (1 / (p : ℝ)) := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 4 ≤ Real.log (p : ℝ) := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2^6)
      (show (2 : ℝ)^6 ≤ p by exact_mod_cast (show (2 : ℕ)^6 ≤ p by omega))
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith only [hl, Real.log_two_gt_d9]
  have h := czValue_bound (Real.log p) k hL (by omega)
  have h6 : Real.exp (6 * Real.log (p : ℝ)) = (p : ℝ)^6 := by
    calc
      _ = Real.exp (Real.log ((p : ℝ)^6)) := by rw [Real.log_pow]; norm_num
      _ = _ := Real.exp_log (by positivity)
  rw [h6] at h
  have he : 13 * Real.log (p : ℝ) * (169/42 - 13 * Real.log (p : ℝ) / (k : ℝ)) *
      lag k (13 * Real.log (p : ℝ)) =
      (13/42 : ℝ) * czValue (Real.log p) k := by unfold czValue; ring
  rw [he, abs_div, abs_of_pos (pow_pos hp0 7), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 13/42)]
  apply (div_le_iff₀ (pow_pos hp0 7)).mpr
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 13/42)).trans
  calc
    _ = (7/6 : ℝ)^k * (p : ℝ)^6 * (13/42 * (71/5)) := by ring
    _ ≤ (7/6 : ℝ)^k * (p : ℝ)^6 * (22/5) :=
      mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = _ := by field_simp <;> ring

end CutConstruction
end
