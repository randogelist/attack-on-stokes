import QQRH_PartB.Spine.GaussianWave
import QQRH_PartB.Spine.ZeroHeight

namespace QQRHPrimeRootArithmetic.PartB
open MeasureTheory Real
noncomputable section

/-- Twice the variance of the score bell, with the original normalization. -/
def wide (t y u : ℝ) : ℝ :=
  Real.exp (-(1 / (8 * t)) * (u - y) ^ 2) / Real.sqrt (4 * Real.pi * t)

private theorem wide_integral {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable (wide t y) ∧ (∫ u : ℝ, wide t y u) = Real.sqrt 2 := by
  let c := 1 / (8 * t)
  have hc : 0 < c := by unfold c; positivity
  constructor
  · exact ((integrable_exp_neg_mul_sq hc).comp_sub_right y).div_const _
  · unfold wide
    rw [integral_div]
    have hi := integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ => Real.exp (-c * u ^ 2)) y
    rw [hi, integral_gaussian]
    have heq : Real.pi / c = 2 * (4 * Real.pi * t) := by
      unfold c
      field_simp
      <;> ring
    rw [heq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_div_cancel_right₀ _ (by positivity)

private theorem profile_domination {r d : ℝ} (hr : 1 ≤ r) :
    |1 / 2 + d| ≤ 2 * Real.exp ((r*d)^2 / 2) ∧
    r * |d ^ 2 + d / 2 - 1 / (2 * r ^ 2)| ≤ 3 * Real.exp ((r*d)^2 / 2) := by
  have hr0 : 0 < r := by linarith
  have ht := Real.add_one_le_exp ((r * d)^2 / 2)
  have h₀ : d^2 ≤ (r*d)^2 := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ r^2 by nlinarith) (sq_nonneg d)]
  have h₁ : r * d^2 ≤ (r*d)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg d)
  have h₂ : 0 ≤ r * (1 / (2 * r ^ 2)) := by positivity
  have h₃ : r * (1 / (2 * r ^ 2)) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  constructor
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg (d+1)], by nlinarith [sq_nonneg (d-1)]⟩
  · rw [← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0]
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (r*d+1), mul_nonneg hr0.le (sq_nonneg d)]
    · nlinarith [sq_nonneg (r*d-1)]

private theorem wave_control {m h : ℕ} (ht : 1 ≤ heatTime h) (b : Bool) (x : ℝ) :
    Real.sqrt (heatTime h) * |scoreSlope m h b x| ≤ 2 ∧
    Real.sqrt (heatTime h) * |scoreBend m h b x| ≤
      3 * wide (heatTime h) (center m h b) x := by
  let r := Real.sqrt (heatTime h)
  let d := scoreDrift m h b x
  let H := scoreBell m h b x
  let W := wide (heatTime h) (center m h b) x
  have ht0 : 0 < heatTime h := by linarith
  have hr : 1 ≤ r := by simpa [r] using Real.sqrt_le_sqrt ht
  have hr2 : r ^ 2 = heatTime h := Real.sq_sqrt ht0.le
  have hH : 0 ≤ H := by unfold H scoreBell; positivity
  have hW : Real.exp ((r*d)^2 / 2) * H = W := by
    unfold H W scoreBell wide
    rw [← mul_div_assoc, ← Real.exp_add, mul_pow, hr2]
    congr 2
    unfold d scoreDrift
    field_simp
    <;> ring
  have hn : r * W ≤ 1 := by
    unfold W wide
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have he : Real.exp (-(1 / (8 * heatTime h)) * (x - center m h b) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    have hrle : r ≤ Real.sqrt (4 * Real.pi * heatTime h) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left ht0.le (by linarith [Real.pi_gt_three]))
    exact (mul_le_of_le_one_right (by linarith : 0 ≤ r) he).trans (by simpa using hrle)
  obtain ⟨h₁,h₂⟩ := profile_domination (d := d) hr
  rw [hr2] at h₂
  constructor
  · unfold scoreSlope
    rw [abs_mul, abs_neg, abs_of_nonneg hH]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hH)
      (by linarith : 0 ≤ r)
    rw [mul_assoc (2 : ℝ), hW] at h
    change r * (|1 / 2 + d| * H) ≤ 2
    linarith only [hn, h]
  · unfold scoreBend
    rw [abs_mul, abs_of_nonneg hH, ← mul_assoc]
    have h := mul_le_mul_of_nonneg_right h₂ hH
    rw [mul_assoc (3 : ℝ), hW] at h
    exact h

theorem variation_le {m h : ℕ} (ht : 1 ≤ heatTime h) (b : Bool)
    {a c : ℝ} (hac : a ≤ c) :
    Real.sqrt (heatTime h) * (|scoreSlope m h b a| + |scoreSlope m h b c| +
      ∫ x in a..c, |scoreBend m h b x|) ≤ 10 := by
  let W := wide (heatTime h) (center m h b)
  have ht0 : 0 < heatTime h := by linarith
  have hn : ∀ x, 0 ≤ W x := by intro x; unfold W wide; positivity
  obtain ⟨hw, hw'⟩ := wide_integral ht0 (center m h b)
  have hwc : Continuous W := by unfold W wide; fun_prop
  have hbc : Continuous (scoreBend m h b) := by
    unfold scoreBend scoreDrift scoreBell
    fun_prop
  have hi : Real.sqrt (heatTime h) * (∫ x in a..c, |scoreBend m h b x|) ≤ 3 * √2 := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ ≤ ∫ x in a..c, 3 * W x :=
        intervalIntegral.integral_mono_on hac
          ((continuous_const.mul hbc.abs).intervalIntegrable a c)
          ((continuous_const.mul hwc).intervalIntegrable a c)
          (fun x _ => (wave_control ht b x).2)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hac]
        have hi' : (∫ x in Set.Ioc a c, W x) ≤ ∫ x, W x :=
          setIntegral_le_integral hw (Filter.Eventually.of_forall hn)
        rw [← hw']
        exact mul_le_mul_of_nonneg_left hi' (by norm_num)
  have h2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [hi, h2, (wave_control (m := m) ht b a).1,
    (wave_control (m := m) ht b c).1]

/-- One rate constant works for every box, shift and admissible width. -/
theorem wave_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (hT : 2 ≤ T) (a c : ℝ),
      4 ≤ Real.exp a → a ≤ c → ∀ (m h : ℕ) (b : Bool), 1 ≤ heatTime h →
        Real.sqrt (heatTime h) * |∫ v in a..c, Real.exp v *
          deriv (gaussWeight m h b) (Real.exp v) * boxSum hT (Real.exp v)| ≤ C := by
  obtain ⟨M, hM, h⟩ := gaussWave_ibp lowHeightExclusion
  refine ⟨5 * M * 10, by positivity, ?_⟩
  intro T hT a c ha hac m k b ht
  have hw := mul_le_mul_of_nonneg_left (h T hT a c ha hac m k b)
    (Real.sqrt_nonneg (heatTime k))
  rw [mul_left_comm (Real.sqrt (heatTime k)) (5 * M)] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left
    (variation_le (m := m) ht b hac) (by positivity))

end
end QQRHPrimeRootArithmetic.PartB
