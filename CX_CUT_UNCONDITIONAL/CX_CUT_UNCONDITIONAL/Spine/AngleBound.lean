import CX_CUT_UNCONDITIONAL.Spine.Angle

/-! Compare the angular amplitude with the absolute speed near the origin.
Away from it, exponential decay bounds the full contribution by 1/10. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction

private theorem angle_small (d a b : ℝ) (hd : 0 ≤ d) (hu : d ≤ 3)
    (ha : a^2 = 84 * d * (1 + 86 * d))
    (hb : 169 * b^2 = d * (84 - d) * (1 + 2 * d)^2) :
    a ≤ (883/20 : ℝ) * |b| := by
  have hq : 9 * (1 + 86 * d) ≤ 100 * (1 + 2 * d)^2 := by
    nlinarith only [sq_nonneg (400 * d - 187)]
  have hs : d * 81 * (1 + 2 * d)^2 ≤ 169 * b^2 := by
    rw [hb]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hu]) hd) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs]
  calc
    a^2 = 84/9 * (d * (9 * (1 + 86 * d))) := by rw [ha]; ring
    _ ≤ 84/9 * (d * (100 * (1 + 2 * d)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hd) (by norm_num)
    _ = 8400/729 * (d * 81 * (1 + 2 * d)^2) := by ring
    _ ≤ 8400/729 * (169 * b^2) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg b)

private theorem angle_large (d a : ℝ) (hd : 3 ≤ d)
    (ha : a^2 = 84 * d * (1 + 86 * d)) : a ≤ 87 * d := by
  have h0 : 0 ≤ d := by linarith only [hd]
  apply le_of_sq_le_sq _ (by positivity)
  rw [ha]
  nlinarith only [h0, mul_le_mul_of_nonneg_left hd h0]

private theorem angle_exp_tail (x : ℝ) (hx : 12 ≤ x) :
    87 * x * Real.exp (-x) ≤ 1/10 := by
  have h1 : (5/2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h12 : (10440 : ℝ) ≤ Real.exp 12 := by
    calc
      _ ≤ (5/2 : ℝ)^12 := by norm_num
      _ ≤ (Real.exp 1)^12 := pow_le_pow_left₀ (by norm_num) h1 12
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  have he : 10440 * (x - 12 + 1) ≤ Real.exp x := by
    calc
      _ ≤ Real.exp 12 * Real.exp (x - 12) :=
        mul_le_mul h12 (Real.add_one_le_exp _) (by linarith only [hx]) (Real.exp_pos _).le
      _ = Real.exp x := by rw [← Real.exp_add, show 12 + (x - 12) = x by ring]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith only [he, hx]

theorem angle_bound (L t a : ℝ) (hL : 4 ≤ L)
    (ha : a^2 = 84 * angleD t * (1 + 86 * angleD t)) :
    L * a * Real.exp (-(L * angleD t)) ≤
      (883/20 : ℝ) * (L * |angleSpeed t| * Real.exp (-(L * angleD t))) + 1/10 := by
  have h0 : 0 ≤ L := by linarith only [hL]
  rcases le_total (angleD t) 3 with hd | hd
  · have hs := angle_small _ _ _ (angleD_nonneg t) hd ha (angleSpeed_sq t)
    calc
      _ ≤ L * (883/20 * |angleSpeed t|) * Real.exp (-(L * angleD t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs h0) (Real.exp_pos _).le
      _ = (883/20 : ℝ) * (L * |angleSpeed t| * Real.exp (-(L * angleD t))) := by ring
      _ ≤ _ := le_add_of_nonneg_right (by norm_num)
  · have hx : 12 ≤ L * angleD t := by
      exact (show (12 : ℝ) ≤ 4 * 3 by norm_num).trans (mul_le_mul hL hd (by norm_num) h0)
    calc
      _ ≤ L * (87 * angleD t) * Real.exp (-(L * angleD t)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (angle_large _ _ hd ha) h0) (Real.exp_pos _).le
      _ = 87 * (L * angleD t) * Real.exp (-(L * angleD t)) := by ring
      _ ≤ 1/10 := angle_exp_tail _ hx
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

end CutConstruction
end
