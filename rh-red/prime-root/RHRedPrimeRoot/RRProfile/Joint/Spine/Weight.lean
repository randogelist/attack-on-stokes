import Mathlib

noncomputable section

namespace RHRedPrimeRoot.RRProfile.Joint

def zeroWeight (m : ℕ) (z : ℂ) : ℂ := (m : ℂ) / (1 - z^2)

theorem zeroWeight_pos {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : |z.re| < 1) :
    0 < (zeroWeight m z).re := by
  have hden : 0 < (1 - z^2).re := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hz
    have hp : 0 < (1 - z.re) * (1 + z.re) :=
      mul_pos (sub_pos.mpr hr) (by linarith)
    rw [Complex.sub_re, Complex.one_re, pow_two, Complex.mul_re]
    nlinarith only [hp, sq_nonneg z.im]
  have hnorm : 0 < Complex.normSq (1 - z^2) := by
    rw [Complex.normSq_apply]
    exact add_pos_of_pos_of_nonneg (mul_pos hden hden) (mul_self_nonneg _)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [zeroWeight, div_eq_mul_inv, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, Complex.inv_re]
  exact mul_pos hm' (div_pos hden hnorm)

theorem zeroWeight_line (m : ℕ) {z : ℂ} (hz : z.re = 0) :
    ‖zeroWeight m z‖ = (zeroWeight m z).re := by
  have hden : 1 - z^2 = ((1 + z.im^2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, hz]
  have hw : zeroWeight m z = (((m : ℝ) / (1 + z.im^2) : ℝ) : ℂ) := by
    rw [zeroWeight, hden]
    push_cast <;> rfl
  rw [hw, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

end RHRedPrimeRoot.RRProfile.Joint

end
