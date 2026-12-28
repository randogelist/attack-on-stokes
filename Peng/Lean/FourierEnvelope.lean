import FourierInterpolation
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform bounds for both logarithmic amplitude tails and the infinite
ratio tail. Everything in this file is independent of the compact test. -/
noncomputable section
namespace Peng.Fourier

theorem cosine_abs (ws : Rows) (hw : ∀ w ∈ ws, 0 ≤ w.1) (t s : ℝ) :
    |S ws t s| ≤ S ws 0 0 := by
  induction ws with
  | nil => simp [S]
  | cons w tail ih =>
    have hp := hw w (by simp)
    have h := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
    have hc : |w.1 * Real.cos (w.2.1*t + w.2.2*s)| ≤ w.1 := by
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_of_le_one_right hp (Real.abs_cos_le_one _)
    have hs := (abs_add_le _ _).trans (add_le_add hc h)
    simpa [S] using hs

theorem S_bound (t s : ℝ) : |S rows t s| ≤ 4/25 := by
  apply (cosine_abs rows rows_pos t s).trans
  have ht := rows_total
  simp only [F,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_div,Real.exp_zero,one_mul] at ht
  linarith only [ht]

theorem F_bound (t s : ℝ) : |F rows t s| ≤ 4/25 := by
  rw [F,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (by nlinarith [sq_nonneg s]))).trans (S_bound _ _)

private theorem exp_bound : Real.exp (9/8) ≤ 16/5 := by
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num)
  rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(9/8) = ↑(9:ℕ)*1 by norm_num,Real.exp_nat_mul]
  have hu : Real.exp 1 ≤ 11/4 := by linarith only [Real.exp_one_lt_d9]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 9).trans (by norm_num)

theorem weighted_F_bound (t : ℝ) {w : ℝ} (hw : 0 < w) :
    4*w*F rows t (Real.log w) ≤ 21/10 := by
  have h : Real.log w + -2*(Real.log w)^2/9 ≤ 9/8 := by
    nlinarith only [sq_nonneg (Real.log w - 9/4)]
  have he := (Real.exp_le_exp.mpr h).trans exp_bound
  rw [Real.exp_add,Real.exp_log hw] at he
  calc
    _ = 4 * (w * Real.exp (-2*(Real.log w)^2/9)) * S rows t (Real.log w) := by
      unfold F
      ring
    _ ≤ 4 * (w * Real.exp (-2*(Real.log w)^2/9)) * (4/25) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (S_bound _ _)) (by positivity)
    _ ≤ 4 * (16/5) * (4/25) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (by norm_num)
    _ ≤ _ := by norm_num

theorem upper_amplitude {w : ℝ} (hw : 0 < w) (h : 5 ≤ Real.log w) : 140 ≤ w := by
  have h₁ : 27/10 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have ht := Real.exp_le_exp.mpr h
  rw [Real.exp_log hw,show (5:ℝ) = ↑(5:ℕ)*1 by norm_num,Real.exp_nat_mul] at ht
  exact le_trans (by norm_num : (140:ℝ) ≤ (27/10)^5)
    ((pow_le_pow_left₀ (by norm_num) h₁ 5).trans ht)

theorem lower_amplitude {w : ℝ} (hw : 0 < w) (h : Real.log w ≤ -3) : w ≤ 1/19 := by
  have h₁ : 27/10 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have ht := Real.exp_le_exp.mpr h
  rw [Real.exp_log hw, Real.exp_neg,show (3:ℝ) = ↑(3:ℕ)*1 by norm_num,Real.exp_nat_mul] at ht
  refine ht.trans ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num : (19:ℝ) ≤ (27/10)^3) (pow_le_pow_left₀ (by norm_num) h₁ 3))


private theorem demand_cap {r k : ℝ} (hk : 0 < k) (hr : k ≤ r) :
    demandSq r ≤ ((1+1/k+(1/k)^2) * (1+(1/k)^2)) / scale^2 := by
  have hp := hk.trans_le hr
  have hsc := scale_pos
  have h1 := one_div_le_one_div_of_le hk hr
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  unfold demandSq
  rw [show 1/r^2 = (1/r)^2 by ring]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have ha : 1+1/r+(1/r)^2 ≤ 1+1/k+(1/k)^2 := by linarith
  have hb : 1+1/r+(1/r)^2 ≤ (1+(1/k)^2)*(1+1/r) := by
    linarith only [h2,show 0 ≤ (1/k)^2*(1/r) by positivity]
  have hc := mul_le_mul ha hb (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg scale)]

theorem demand_upper {r : ℝ} (hr : 1 ≤ r) : demandSq r ≤ 6 :=
  (demand_cap (by norm_num) hr).trans (by norm_num [scale])

theorem demand_middle {r : ℝ} (hr : 15 ≤ r) : demandSq r ≤ 2 :=
  (demand_cap (by norm_num) hr).trans (by norm_num [scale])

theorem demand_tail {r : ℝ} (hr : 5000 ≤ r) : demandSq r ≤ 99955/100000 :=
  (demand_cap (by norm_num) hr).trans (by norm_num [scale])

theorem demand_lower {r : ℝ} (hr : 0 < r) : 9/10 ≤ demandSq r := by
  have hsc := scale_pos
  unfold demandSq
  apply (le_div_iff₀ (by positivity)).mpr
  have ha : 9/10 * scale^2 ≤ 1 := by norm_num [scale]
  have hb : 1+1/r ≤ 1+1/r+1/r^2 := le_add_of_nonneg_right (by positivity)
  have hc := mul_le_mul ((ha.trans (by linarith [show 0 < 1/r by positivity])).trans hb)
    hb (by positivity) (by positivity)
  linarith only [hc]

end Peng.Fourier
