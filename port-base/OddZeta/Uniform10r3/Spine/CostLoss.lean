import OddZeta.Uniform10r3.Spine.CircleDet
import OddZeta.Uniform10r3.Spine.Cancellation

/-! A uniform O(R log R) loss for the circle cost and both truncated alternants. -/
noncomputable section
namespace UniformOddZeta.Sampling

def loss (r b x : ℝ) : ℝ :=
  r * (6 * b + b * |b0 x| + 5 + 10 * r + 2 * b ^ 2)

theorem loss_nonneg (r b x : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b) : 0 ≤ loss r b x := by
  unfold loss
  positivity

theorem log_ge_one (R : ℝ) (hR : 4 ≤ R) : 1 ≤ Real.log R := by
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  refine le_trans ?_ (Real.log_le_log (by norm_num : (0 : ℝ) < 4) hR)
  rw [h4]
  norm_num at h2
  linarith only [h2]

set_option maxHeartbeats 800000 in
theorem cost_loss (K R r n b x : ℝ) (hR : 4 ≤ R) (hK : 1 ≤ K) (hKn : K ≤ n)
    (hnR : n ≤ r * R) (hb : 0 ≤ b) (hd : n - K ≤ b) (hn : n = C x * (r * R)) :
    Fourier.circleCost K R (r * R) x + 2 * K * b ^ 2 * Real.log 2 -
      2 * K * (K - 1) * Real.log R ≤
    (r * R) ^ 2 * (analyticRate x - 2 * C x ^ 2 * Real.log R) +
      loss r b x * R * Real.log R := by
  have hR0 : 0 < R := by linarith only [hR]
  have hk : 0 ≤ K := by linarith only [hK]
  have hKN := hKn.trans hnR
  have hN := hk.trans hKN
  have hr : 0 ≤ r := by
    by_contra! h
    exact (mul_neg_of_neg_of_pos h hR0).not_ge hN
  have hl := log_ge_one R hR
  have hl0 : 0 ≤ Real.log R := by linarith only [hl]
  have h4 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hR
  have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ R by linarith only [hR])
  have hs : n ^ 2 - K ^ 2 ≤ 2 * (r * R) * b := by
    rw [show n ^ 2 - K ^ 2 = (n + K) * (n - K) by ring]
    exact mul_le_mul (by linarith only [hnR, hKN]) hd (sub_nonneg.mpr hKn) (by positivity)
  have hs4 := mul_le_mul hs h4 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
    (by positivity)
  have hsR := mul_le_mul_of_nonneg_right hs hl0
  have hb0 : r * R * (K - n) * b0 x ≤ r * R * b * |b0 x| * Real.log R := by
    have hu : (K - n) * b0 x ≤ b * |b0 x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hKn), neg_sub]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    rw [mul_assoc (r * R) (K - n)]
    refine (mul_le_mul_of_nonneg_left hu hN).trans ?_
    rw [← mul_assoc (r * R) b]
    exact le_mul_of_one_le_right (by positivity) hl
  have hk4 := mul_le_mul hKN h4 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) hN
  have hkR := mul_le_mul_of_nonneg_right hKN hl0
  have hq : 10 * K ^ 2 / R ≤ 10 * r ^ 2 * R * Real.log R := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ 10 * r ^ 2 * R) hl)
    rw [div_le_iff₀ hR0]
    nlinarith only [mul_le_mul hKN hKN hk hN]
  have ha : 2 * K * b ^ 2 * Real.log 2 ≤ 2 * (r * R) * b ^ 2 * Real.log R :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hKN]) (sq_nonneg b))
      h2 (Real.log_nonneg (by norm_num)) (by positivity)
  have he : (r * R) ^ 2 * (analyticRate x - 2 * C x ^ 2 * Real.log R) =
      (r * R) ^ 2 * T x - n ^ 2 * (Real.log 4 + 2 * Real.log R) := by
    unfold analyticRate
    rw [hn]
    ring
  rw [he]
  unfold Fourier.circleCost loss
  rw [← hn]
  linear_combination hs4 + 2 * hsR + hb0 + hk4 + hq + 4 * hkR + ha

end UniformOddZeta.Sampling
