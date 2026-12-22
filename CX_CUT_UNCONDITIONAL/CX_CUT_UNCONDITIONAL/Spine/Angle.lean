import UniversalRows

/-! The angular parameter and the exact variation of its exponential weight. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction

def angleD (t : ℝ) : ℝ := 42 * (1 + Real.cos t) / (85 - 84 * Real.cos t)

def angleSpeed (t : ℝ) : ℝ :=
  42 * 169 * Real.sin t / (85 - 84 * Real.cos t)^2

private theorem angle_den_pos (t : ℝ) : 0 < 85 - 84 * Real.cos t := by
  linarith only [Real.cos_le_one t]

theorem angleD_nonneg (t : ℝ) : 0 ≤ angleD t := by
  have h : 0 ≤ 1 + Real.cos t := by linarith only [Real.neg_one_le_cos t]
  unfold angleD
  exact div_nonneg (mul_nonneg (by norm_num) h) (angle_den_pos t).le

theorem angleSpeed_sq (t : ℝ) :
    169 * (angleSpeed t)^2 =
      angleD t * (84 - angleD t) * (1 + 2 * angleD t)^2 := by
  have hd := (angle_den_pos t).ne'
  unfold angleSpeed angleD
  rw [div_pow, mul_pow, Real.sin_sq]
  field_simp [hd] <;> ring

private theorem angleD_deriv (t : ℝ) : HasDerivAt angleD (-angleSpeed t) t := by
  have hn : HasDerivAt (fun x : ℝ => 42 * (1 + Real.cos x)) (42 * -Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_add 1).const_mul 42
  have hd : HasDerivAt (fun x : ℝ => 85 - 84 * Real.cos x) (-(84 * -Real.sin t)) t :=
    ((Real.hasDerivAt_cos t).const_mul 84).const_sub 85
  rw [show -angleSpeed t =
    (42 * -Real.sin t * (85 - 84 * Real.cos t) -
      42 * (1 + Real.cos t) * (-(84 * -Real.sin t))) / (85 - 84 * Real.cos t)^2 by
        unfold angleSpeed
        ring]
  exact hn.fun_div hd (angle_den_pos t).ne'

theorem angleD_continuous : Continuous angleD :=
  continuous_iff_continuousAt.mpr fun t => (angleD_deriv t).continuousAt

theorem angleSpeed_continuous : Continuous angleSpeed := by
  unfold angleSpeed
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · exact fun t => pow_ne_zero 2 (angle_den_pos t).ne'

private theorem angleSpeed_first {t : ℝ} (ht : t ∈ Set.Icc 0 Real.pi) :
    0 ≤ angleSpeed t := by
  unfold angleSpeed
  exact div_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_mem_Icc ht)) (sq_nonneg _)

private theorem angleSpeed_second {t : ℝ} (ht : t ∈ Set.Icc Real.pi (2 * Real.pi)) :
    angleSpeed t ≤ 0 := by
  have hs : Real.sin t ≤ 0 := by
    rw [← Real.sin_sub_two_pi t]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr ht.2)
      (by linarith only [ht.1])
  unfold angleSpeed
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hs)
    (sq_nonneg _)

/-- On each semicircle the integrand is the derivative of a function taking
values in an interval of length one. -/
theorem angle_integral (L : ℝ) (hL : 4 ≤ L) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      L * |angleSpeed t| * Real.exp (-(L * angleD t))) ≤ 2 := by
  let F (t : ℝ) := Real.exp (-(L * angleD t))
  let g (t : ℝ) := L * |angleSpeed t| * F t
  have hF (t : ℝ) : HasDerivAt F (L * angleSpeed t * F t) t := by
    rw [show L * angleSpeed t * F t = F t * (-(L * -angleSpeed t)) by ring]
    exact ((angleD_deriv t).const_mul L).neg.exp
  have hc : Continuous F :=
    continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hg : Continuous g := (continuous_const.mul angleSpeed_continuous.abs).mul hc
  have first : (∫ t in (0 : ℝ)..Real.pi, g t) = F Real.pi - F 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := g)
      ?_ (hg.intervalIntegrable _ _)
    intro t ht
    rw [Set.uIcc_of_le Real.pi_nonneg] at ht
    unfold g
    rw [abs_of_nonneg (angleSpeed_first ht)]
    exact hF t
  have second : (∫ t in Real.pi..(2 * Real.pi), g t) =
      -F (2 * Real.pi) - -F Real.pi := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -F t) (f' := g)
      ?_ (hg.intervalIntegrable _ _)
    intro t ht
    rw [Set.uIcc_of_le (show Real.pi ≤ 2 * Real.pi by linarith only [Real.pi_pos])] at ht
    unfold g
    rw [abs_of_nonpos (angleSpeed_second ht), mul_neg, neg_mul]
    exact (hF t).neg
  have top : F Real.pi ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (by linarith only [hL]) (angleD_nonneg _)))
  have pos (t : ℝ) : 0 < F t := Real.exp_pos _
  change (∫ t in (0 : ℝ)..(2 * Real.pi), g t) ≤ 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hg.intervalIntegrable 0 Real.pi) (hg.intervalIntegrable Real.pi (2 * Real.pi)),
    first, second]
  linarith only [top, pos 0, pos (2 * Real.pi)]

end CutConstruction
end
