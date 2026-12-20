import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.FieldRow

/-!
# O02. The 3-4-1 inequality for Dedekind zeta

The Euler logarithm has real nonnegative coefficients at every integer
index, including powers of ramified primes. A vertical translation rotates
each coefficient by a unit phase. The three real parts combine to a square.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open NumberField Complex WX03.Descent

variable (K : Type) [Field K] [NumberField K]

theorem fieldRow_im_zero (n : ℕ) : (fieldRow K n).im = 0 := by
  rw [fieldRow, WX01.PlaceLog.coeff, Complex.im_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  have he : WX01.PlaceLog.weight (fun _ : WX02.Place K => (1 : ℂ)) x =
      ((1 / ((x.2 : ℝ) + 1) : ℝ) : ℂ) := by
    simp only [WX01.PlaceLog.weight, one_pow, ofReal_div, ofReal_one,
      ofReal_add, ofReal_natCast]
  rw [he, ofReal_im]

theorem phase_nonneg {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (a : ℂ).re + 4 * ((a : ℂ) * z).re + ((a : ℂ) * z ^ 2).re := by
  have hi := sq_norm_sub_sq_re z
  rw [hz] at hi
  have hs : (z ^ 2).re = 2 * z.re ^ 2 - 1 := by
    rw [sq, mul_re]
    nlinarith only [hi]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hs]
  calc
    0 ≤ 2 * a * (1 + z.re) ^ 2 := by positivity
    _ = _ := by ring

theorem log_term_nonneg (u t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fieldRow K) (u : ℂ) n).re +
      4 * (LSeries.term (fieldRow K) (u + I * t) n).re +
        (LSeries.term (fieldRow K) (u + 2 * I * t) n).re := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let a := (fieldRow K n).re * (n : ℝ) ^ (-u)
  have ha : 0 ≤ a := mul_nonneg (SplitPNT.fieldRow_re_nonneg K n)
    (Real.rpow_nonneg hp.le _)
  have hc : ((fieldRow K n).re : ℂ) = fieldRow K n := by
    apply Complex.ext
    · exact ofReal_re _
    · rw [ofReal_im, fieldRow_im_zero]
  have he : fieldRow K n * (n : ℂ) ^ (-(u : ℂ)) = (a : ℂ) := by
    unfold a
    rw [ofReal_mul, hc, ofReal_cpow hp.le, ofReal_natCast, ofReal_neg]
  have hf : fieldRow K 0 = 0 := row_support K not_isPrimePow_zero
  have hshift (w : ℂ) :
      LSeries.term (fieldRow K) (u + w) n = (a : ℂ) * (n : ℂ) ^ (-w) := by
    rw [LSeries.term_def₀ hf, neg_add, cpow_add _ _ hn', ← mul_assoc, he]
  have hz : ‖(n : ℂ) ^ (-(I * t))‖ = 1 := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hp]
    simp only [neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
      mul_zero, sub_self, neg_zero, Real.rpow_zero]
  rw [hshift (I * t), hshift (2 * I * t), LSeries.term_def₀ hf, he,
    show -(2 * I * t) = (2 : ℕ) * -(I * t) by ring, cpow_nat_mul]
  exact phase_nonneg ha hz

/-- Positivity uses only the Euler product on the right of one. -/
theorem zeta_product {x : ℝ} (hx : 0 < x) (t : ℝ) :
    1 ≤ ‖NumberField.dedekindZeta K (1 + x) ^ 3 *
      NumberField.dedekindZeta K (1 + x + Complex.I * t) ^ 4 *
      NumberField.dedekindZeta K (1 + x + 2 * Complex.I * t)‖ := by
  have hr : 1 < (1 + x : ℂ).re ∧ 1 < (1 + x + I * t).re ∧
      1 < (1 + x + 2 * I * t).re := by
    simp only [add_re, one_re, ofReal_re, lt_add_iff_pos_right, hx, mul_re, I_re,
      zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero, re_ofNat, im_ofNat,
      mul_one, mul_im, and_self]
  obtain ⟨h₀, e₀⟩ := (row_log K).right _ hr.1
  obtain ⟨h₁, e₁⟩ := (row_log K).right _ hr.2.1
  obtain ⟨h₂, e₂⟩ := (row_log K).right _ hr.2.2
  unfold LSeriesSummable at h₀ h₁ h₂
  have hs := (((Complex.hasSum_re h₀.hasSum).mul_left 3).add
    ((Complex.hasSum_re h₁.hasSum).mul_left 4)).add (Complex.hasSum_re h₂.hasSum)
  rw [e₀, e₁, e₂]
  simp only [← exp_nat_mul, Nat.cast_ofNat, ← exp_add, norm_exp, add_re, mul_re,
    re_ofNat, im_ofNat, zero_mul, sub_zero, Real.one_le_exp_iff]
  unfold LSeries
  rw [← hs.tsum_eq]
  refine tsum_nonneg fun n => ?_
  simpa only [ofReal_add, ofReal_one] using log_term_nonneg K (1 + x) t n

end Secondgen.Admission.OddURH.O02Riesz

end
