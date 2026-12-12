import OddZeta.Uniform10r3.Spine.ChordSeries

/-! Regularization of a pair of reciprocal nodes before summing the log series. -/
noncomputable section
namespace UniformOddZeta.Fourier

theorem diskChord_sq (ρ θ : ℝ) :
    (diskChord ρ θ) ^ 2 = (1 - ρ) ^ 2 + ρ * (2 - 2 * Real.cos θ) := by
  unfold diskChord
  have h := Complex.sq_norm_sub_sq_re (1 - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
    sub_zero, add_zero, zero_add] at h
  linear_combination h + ρ ^ 2 * Real.sin_sq_add_cos_sq θ

theorem diskChord_pos (ρ θ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    0 < diskChord ρ θ := by
  have hz : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  unfold diskChord
  apply norm_pos_iff.mpr
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hz
  exact lt_irrefl _ hz

private theorem unit_pair (x y : ℝ) :
    diskChord 1 (x + y) * diskChord 1 (x - y) =
      4 * |(1 + Real.cos x) / 2 - (1 + Real.cos y) / 2| := by
  have ha : 0 ≤ diskChord 1 (x + y) := by unfold diskChord; exact norm_nonneg _
  have hb : 0 ≤ diskChord 1 (x - y) := by unfold diskChord; exact norm_nonneg _
  have hs : (diskChord 1 (x + y) * diskChord 1 (x - y)) ^ 2 =
      (4 * ((1 + Real.cos x) / 2 - (1 + Real.cos y) / 2)) ^ 2 := by
    rw [mul_pow, diskChord_sq, diskChord_sq, ← chord_identity]
    norm_num
  have he := congrArg Real.sqrt hs
  rw [Real.sqrt_sq (mul_nonneg ha hb), Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at he
  exact he

theorem chord_bound (ρ x y : ℝ) (u v : ℂ) (h0 : 0 < ρ) (h1 : ρ < 1)
    (he : 4 * ρ * (‖u - (↑((1 + Real.cos x) / 2 : ℝ) : ℂ)‖ +
      ‖v - (↑((1 + Real.cos y) / 2 : ℝ) : ℂ)‖) ≤ (1 - ρ) ^ 2)
    (hne : u ≠ v) :
    Real.log ‖u - v‖ ≤ Real.log (diskChord ρ (x + y)) +
      Real.log (diskChord ρ (x - y)) - Real.log (4 * ρ) := by
  let X := (1 + Real.cos x) / 2
  let Y := (1 + Real.cos y) / 2
  have tri : ‖u - v‖ ≤ (‖u - (X : ℂ)‖ + ‖v - (Y : ℂ)‖) + |X - Y| := by
    calc
      _ = ‖((u - (X : ℂ)) - (v - (Y : ℂ))) + (↑(X - Y) : ℂ)‖ := by
        rw [Complex.ofReal_sub, show ((u - (X : ℂ)) - (v - (Y : ℂ))) +
          ((X : ℂ) - (Y : ℂ)) = u - v by ring]
      _ ≤ ‖(u - (X : ℂ)) - (v - (Y : ℂ))‖ + ‖(↑(X - Y) : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add (norm_sub_le _ _) le_rfl
  have sq (θ : ℝ) :
      diskChord ρ θ ^ 2 = (1 - ρ) ^ 2 + ρ * diskChord 1 θ ^ 2 := by
    rw [diskChord_sq, diskChord_sq]
    norm_num
  have hp := regularized_pair ρ (diskChord 1 (x + y)) (diskChord 1 (x - y))
    (diskChord ρ (x + y)) (diskChord ρ (x - y)) h0.le
    (diskChord_pos ρ (x + y) h0.le h1).le (diskChord_pos ρ (x - y) h0.le h1).le
    (sq (x + y)) (sq (x - y))
  rw [mul_assoc ρ, unit_pair] at hp
  have h4 : 0 < 4 * ρ := by positivity
  have hnorm : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have bound : 4 * ρ * ‖u - v‖ ≤ diskChord ρ (x + y) * diskChord ρ (x - y) := by
    refine (mul_le_mul_of_nonneg_left tri h4.le).trans (le_trans ?_ hp)
    rw [mul_add]
    exact add_le_add he (le_of_eq (by unfold X Y; ring))
  have hl := Real.log_le_log (mul_pos h4 hnorm) bound
  rw [Real.log_mul h4.ne' hnorm.ne',
    Real.log_mul (diskChord_pos ρ (x + y) h0.le h1).ne'
      (diskChord_pos ρ (x - y) h0.le h1).ne'] at hl
  linarith only [hl]

end UniformOddZeta.Fourier
