import Mathlib

namespace RHRedPrimeRoot.RRProfile.Joint

theorem peak_strict {z : ℂ} (hon : z.re = 0) (hn : z ≠ 0) :
    ‖1 - 4 * (1 / (1 - z^2)) * (1 - 1 / (1 - z^2))‖ < 1 := by
  have hi : z.im ≠ 0 := by
    intro h
    apply hn
    apply Complex.ext <;> simp [hon, h]
  have hden : 1 - z^2 = ((1 + z.im^2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, hon]
  let t : ℝ := 1 / (1 + z.im^2)
  have hsq : 0 < z.im^2 := sq_pos_of_ne_zero hi
  have ht0 : 0 < t := by
    dsimp [t]
    positivity
  have ht1 : t < 1 := by
    dsimp [t]
    apply (div_lt_one (by positivity : 0 < 1 + z.im^2)).2
    linarith only [hsq]
  have hcast : 1 / (1 - z^2) = (t : ℂ) := by
    rw [hden]
    dsimp [t]
    push_cast <;> rfl
  have hid : (1 : ℂ) - 4 * (t : ℂ) * (1 - (t : ℂ)) =
      (((1 - 2 * t)^2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, hid, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith only [mul_pos ht0 (sub_pos.mpr ht1)]

end RHRedPrimeRoot.RRProfile.Joint
