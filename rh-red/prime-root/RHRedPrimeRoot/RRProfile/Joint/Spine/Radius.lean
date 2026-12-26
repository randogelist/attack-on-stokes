import RHRedPrimeRoot.RRProfile.BX23.main

set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.Joint

open RHRedPrimeRoot.RRProfile.BX23

/-- Above this height the squared Cayley base is bounded by the chosen radius. -/
theorem cayley_le_of_high {z : ℂ} (hz : |z.re| < 1) {r : ℝ} (hr : 1 < r)
    (hy : 4 / (r - 1) ≤ z.im ^ 2) : ‖cayleySquared z‖ ≤ r := by
  have hre : z.re < 1 := (abs_lt.mp hz).2
  have hn : z - 1 ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hfour := (div_le_iff₀ (sub_pos.mpr hr)).mp hy
  have hextra := mul_nonneg (sq_nonneg (z.re - 1)) (sub_nonneg.mpr hr.le)
  unfold cayleySquared
  rw [norm_pow, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
    div_le_iff₀ (Complex.normSq_pos.mpr hn)]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im]
  linarith only [hre, hfour, hextra]

/-- Reflection through the center interchanges the two reciprocal bases. -/
theorem cayley_neg {z : ℂ} (hz : |z.re| < 1) :
    cayleySquared (-z) = (cayleySquared z)⁻¹ := by
  clear hz
  unfold cayleySquared
  rw [show -z + 1 = -(z - 1) by ring, show -z - 1 = -(z + 1) by ring,
    neg_div_neg_eq, ← inv_pow, inv_div]

end RHRedPrimeRoot.RRProfile.Joint
