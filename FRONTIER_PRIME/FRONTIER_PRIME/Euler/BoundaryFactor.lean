import FRONTIER_PRIME.Expanded
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The de la Vallée Poussin inequality for a single geometric Euler factor. -/

namespace FrontierPrime.Expanded
set_option autoImplicit false

private theorem circle_nonneg {v : ℂ} (hv : ‖v‖ = 1) :
    0 ≤ 3 + 4 * v.re + (v ^ 2).re := by
  have hs := Complex.normSq_eq_norm_sq v
  rw [Complex.normSq_apply, hv, one_pow] at hs
  rw [pow_two, Complex.mul_re]
  nlinarith only [hs, sq_nonneg (1 + v.re)]

private theorem radial_log {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    {u : ℂ} (hu : ‖u‖ = 1) :
    HasSum (fun n : ℕ => r ^ n * (u ^ n).re / (n : ℝ))
      (-Real.log ‖1 - (r : ℂ) * u‖) := by
  have hd : ‖(r : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr, hu, mul_one]
    exact hr1
  simpa only [Complex.neg_re, Complex.log_re, Complex.div_natCast_re,
    mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul] using
    Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hd)

private theorem geometric_log_nonneg {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    {u : ℂ} (hu : ‖u‖ = 1) :
    0 ≤ 3 * (-Real.log ‖1 - (r : ℂ)‖) + 4 * (-Real.log ‖1 - (r : ℂ) * u‖)
      + (-Real.log ‖1 - (r : ℂ) * u ^ 2‖) := by
  have h0 := radial_log hr hr1 (u := 1) norm_one
  simp only [one_pow, Complex.one_re, mul_one] at h0
  have h1 := radial_log hr hr1 hu
  have h2 := radial_log hr hr1 (u := u ^ 2) (by rw [norm_pow, hu, one_pow])
  have hs := ((h0.mul_left 3).add (h1.mul_left 4)).add h2
  rw [← hs.tsum_eq]
  refine tsum_nonneg fun n => ?_
  change 0 ≤ 3 * (r ^ n / (n : ℝ)) + 4 * (r ^ n * (u ^ n).re / (n : ℝ))
    + r ^ n * ((u ^ 2) ^ n).re / (n : ℝ)
  have he : (u ^ 2) ^ n = (u ^ n) ^ 2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  have hp := circle_nonneg (v := u ^ n) (by rw [norm_pow, hu, one_pow])
  rw [he]
  calc
    0 ≤ r ^ n * (3 + 4 * (u ^ n).re + ((u ^ n) ^ 2).re) / (n : ℝ) :=
      div_nonneg (mul_nonneg (pow_nonneg hr n) hp) (Nat.cast_nonneg n)
    _ = _ := by ring

private theorem disk_norm_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ‖1 - z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one] at h
  exact (sub_pos.mpr hz).trans_le h

/-- The logarithmic series at the three phases combine term by term into
`2 * r^n * (1 + Re (u^n))^2 / n`, including a zero term at n = 0. -/
theorem geometric_inequality {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ‖1 - (r : ℂ)‖ ^ 3 * ‖1 - (r : ℂ) * u‖ ^ 4 * ‖1 - (r : ℂ) * u ^ 2‖ ≤ 1 := by
  have h0 : 0 < ‖1 - (r : ℂ)‖ := disk_norm_pos (by rwa [Complex.norm_of_nonneg hr])
  have h1 : 0 < ‖1 - (r : ℂ) * u‖ := disk_norm_pos (by
    rwa [norm_mul, Complex.norm_of_nonneg hr, hu, mul_one])
  have h2 : 0 < ‖1 - (r : ℂ) * u ^ 2‖ := disk_norm_pos (by
    rwa [norm_mul, Complex.norm_of_nonneg hr, norm_pow, hu, one_pow, mul_one])
  have h01 := mul_pos (pow_pos h0 3) (pow_pos h1 4)
  apply (Real.log_nonpos_iff (mul_pos h01 h2).le).mp
  rw [Real.log_mul h01.ne' h2.ne', Real.log_mul (pow_pos h0 3).ne' (pow_pos h1 4).ne',
    Real.log_pow, Real.log_pow]
  simp only [Nat.cast_ofNat]
  linarith only [geometric_log_nonneg hr hr1 hu]

end FrontierPrime.Expanded
