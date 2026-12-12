import OddZeta.Uniform10r3.Spine.DiskDistortion

/-! Control of the full complex weight, including the power extracted
from both determinants, by its value at the real sampling point. -/
noncomputable section
namespace UniformOddZeta.Sampling

def factorCount (r t : ℕ) : ℕ :=
  1 + (2 * M t + 1) * r + (2 * poleEnd t + 1) * cutoff r + 4 * halfDegree r t

private theorem quotient_distortion {x y a b c d E : ℝ} (n m r q N : ℕ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (hE : 0 ≤ E)
    (hyx : y ≤ x * E) (hba : b ≤ a * E ^ n) (hcd : c ≤ d * E ^ m) :
    y * b ^ r / d ^ q * y ^ N ≤
      (x * a ^ r / c ^ q * x ^ N) * E ^ (1 + n * r + m * q + N) := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (pow_pos hd q) (pow_pos hc q)).mpr
  calc
    _ ≤ (x * E) * (a * E ^ n) ^ r * (x * E) ^ N * (d * E ^ m) ^ q := by
      have h₁ := mul_le_mul hyx (pow_le_pow_left₀ hb hba r)
        (pow_nonneg hb r) (mul_nonneg hx hE)
      have h₂ := mul_le_mul h₁ (pow_le_pow_left₀ hy hyx N)
        (pow_nonneg hy N) (by positivity)
      exact mul_le_mul h₂ (pow_le_pow_left₀ hc.le hcd q)
        (pow_nonneg hc.le q) (by positivity)
    _ = _ := by
      simp only [mul_pow, pow_add, pow_one, pow_mul]
      ring

theorem wc_distortion (r t : ℕ) (x : ℝ) (u : ℂ)
    (hx : (M t : ℝ) + 1 ≤ x) (hu : ‖u‖ ≤ 1 / 2) :
    ‖wc r t ((x : ℂ) + u)‖ * ‖(x : ℂ) + u‖ ^ (4 * halfDegree r t) ≤
      (‖wc r t (x : ℂ)‖ * x ^ (4 * halfDegree r t)) *
        Real.exp (2 * ‖u‖) ^ factorCount r t := by
  have hm : (0 : ℝ) ≤ M t := Nat.cast_nonneg _
  have hx1 : 1 ≤ x := by linarith only [hm, hx]
  have hx0 : 0 ≤ x := by linarith only [hx1]
  have hxnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have ha : (poleEnd t : ℝ) ≤ (M t : ℝ) := by
    exact_mod_cast (show poleEnd t ≤ M t by unfold M poleEnd; omega)
  have hax : (poleEnd t : ℝ) + 1 ≤ x := by linarith only [ha, hx]
  have hreal : (poleEnd t : ℝ) < (x : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith only [hax]
  have hcomplex : (poleEnd t : ℝ) < ((x : ℂ) + u).re := by
    have hu' := (abs_le.mp ((Complex.abs_re_le_norm u).trans hu)).1
    rw [Complex.add_re, Complex.ofReal_re]
    linarith only [hax, hu']
  have hc := norm_pos_iff.mpr (DC_ne _ _ hreal)
  have hd := norm_pos_iff.mpr (DC_ne _ _ hcomplex)
  simp only [wc, factorCount, norm_div, norm_mul, norm_pow, hxnorm]
  exact quotient_distortion (2 * M t + 1) (2 * poleEnd t + 1) r (cutoff r)
    (4 * halfDegree r t) hx0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    hc hd (Real.exp_pos _).le (factor_distortion x u hx1 hu).1
    (DC_distortion (M t) x u hx hu).1 (DC_distortion (poleEnd t) x u hax hu).2

end UniformOddZeta.Sampling
