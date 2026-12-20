import FRONTIER_PRIME.AxisUnit.Defs

/-! Moments of an individual zero. The two correction terms from partial
fractions are affine in the sample point. -/

namespace FrontierPrime.AU
set_option autoImplicit false

private theorem exponent_pos {z : ℂ} (hz : z.re < 1) : 0 < ((3 : ℂ) - z).re := by
  rw [Complex.sub_re, Complex.re_ofNat]
  linarith

private theorem ne_zero_of_pos_re {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro he
  rw [he, Complex.zero_re] at hz
  exact (lt_irrefl _) hz

theorem zero_cont {z : ℂ} (hz : TheEndOfRH.InCriticalStrip z) :
    Continuous (zeroProfile z) := by
  unfold zeroProfile
  exact Complex.continuous_re.comp
    ((Complex.continuous_ofReal_cpow_const (exponent_pos hz.2)).div_const (z * (z + 1)))

private theorem profile_integral (k : ℕ) {z : ℂ} (hz : z.re < 1) :
    moment k (zeroProfile z) =
      (1 / ((s k : ℂ) - z) / (z * (z + 1))).re := by
  let w := ((2 * k : ℕ) : ℂ) + ((3 : ℂ) - z)
  have hw : 0 < w.re := by
    dsimp only [w]
    rw [Complex.add_re, Complex.natCast_re]
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (exponent_pos hz)
  have hw1 : w + 1 ≠ 0 := by
    apply ne_zero_of_pos_re
    rw [Complex.add_re, Complex.one_re]
    linarith
  have he : w + 1 = (s k : ℂ) - z := by
    dsimp only [w, s]
    push_cast
    ring
  have hi : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ w / (z * (z + 1)))
      MeasureTheory.volume 0 1 :=
    ((Complex.continuous_ofReal_cpow_const hw).div_const _).intervalIntegrable _ _
  calc
    _ = ∫ t : ℝ in (0 : ℝ)..1, ((t : ℂ) ^ w / (z * (z + 1))).re := by
      unfold moment zeroProfile
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      dsimp only [w]
      rw [← Complex.re_ofReal_mul, Complex.ofReal_pow, ← mul_div_assoc,
        Complex.cpow_add _ _ ht0, Complex.cpow_natCast]
    _ = (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ w / (z * (z + 1))).re :=
      Complex.reCLM.intervalIntegral_comp_comm hi
    _ = _ := by
      rw [intervalIntegral.integral_div, integral_cpow (r := w)
        (Or.inl (by linarith : -1 < w.re)), Complex.ofReal_one, Complex.ofReal_zero,
        Complex.one_cpow, Complex.zero_cpow hw1, sub_zero, he]

private theorem reciprocal_re (k : ℕ) (z : ℂ) :
    (1 / ((s k : ℂ) - z)).re = UC.poisson (k + 2) z := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_mul_neg]
  unfold s UC.poisson
  rw [pow_two, pow_two]

private theorem partial_fractions {x z : ℂ} (h0 : z ≠ 0) (h1 : z + 1 ≠ 0)
    (hx : x - z ≠ 0) :
    x * (x + 1) * (1 / (x - z) / (z * (z + 1))) =
      1 / (x - z) + (x + 1) * (1 / z) - x * (1 / (z + 1)) := by
  field_simp <;> ring

theorem zero_moment (k : ℕ) {z : ℂ} (hz : TheEndOfRH.InCriticalStrip z) :
    scale k * moment k (zeroProfile z) =
      UC.poisson (k + 2) z + (s k + 1) * (1 / z).re - s k * (1 / (z + 1)).re := by
  have h1 : z + 1 ≠ 0 := by
    apply ne_zero_of_pos_re
    rw [Complex.add_re, Complex.one_re]
    exact add_pos hz.1 zero_lt_one
  have hx : (s k : ℂ) - z ≠ 0 := by
    apply ne_zero_of_pos_re
    rw [Complex.sub_re, Complex.ofReal_re]
    unfold s
    push_cast
    linarith [hz.2, Nat.cast_nonneg (α := ℝ) k]
  have hp : (scale k : ℂ) * (1 / ((s k : ℂ) - z) / (z * (z + 1))) =
      1 / ((s k : ℂ) - z) + ((s k + 1 : ℝ) : ℂ) * (1 / z) -
        (s k : ℂ) * (1 / (z + 1)) := by
    unfold scale
    rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
    exact partial_fractions (ne_zero_of_pos_re hz.1) h1 hx
  rw [profile_integral k hz.2, ← Complex.re_ofReal_mul, hp, Complex.sub_re,
    Complex.add_re, reciprocal_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

end FrontierPrime.AU
