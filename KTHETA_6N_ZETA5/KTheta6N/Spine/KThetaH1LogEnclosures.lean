import KTheta6N.Spine.KThetaAtanhDerivativeBounds

/-!
Candidate semantic enclosures for the finite H1 scalar-energy certificate.

This source has not been compiled or audited.  It uses the candidate
`KThetaAtanhDerivativeBounds.log_bounds_for_x`; it proves neither the global
potential cap nor the H1 endpoint.  The only numerical inputs below are
exact rationals.  No new axioms or admissions are introduced.
-/

namespace KTheta.H1LogEnclosures
noncomputable section

open KTheta.AtanhDerivativeBounds

/-- The lower and upper rational bounds used for `log 2` in the four-term
certificate. -/
theorem log_two_bounds :
    (693134 / 1000000 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (693148 / 1000000 : ℝ) := by
  have h := log_bounds_for_x (2 : ℝ) (by norm_num) (by norm_num)
  dsimp only at h
  norm_num [poly, remBound] at h
  constructor <;> linarith

/-- The negative coefficient of `log (3/2)` requires a lower enclosure. -/
theorem log_three_halves_lower :
    (405464 / 1000000 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
  have h := log_bounds_for_x (3 / 2 : ℝ) (by norm_num) (by norm_num)
  dsimp only at h
  norm_num [poly, remBound] at h
  linarith

/-- A rational upper certificate for the four-term expression transfers to
the real logarithm after the analytic remainder theorem is supplied. -/
theorem log_le_of_four_term_certificate (x upper : ℝ)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2)
    (hcert : poly ((x - 1) / (x + 1)) +
      remBound ((x - 1) / (x + 1)) ≤ upper) :
    Real.log x ≤ upper := by
  exact (log_bounds_for_x x hx1 hx2).2.trans hcert

/-- The five distinct mantissas appearing in the ten frozen radii.
Some mantissas repeat after powers-of-two range reduction. -/
theorem frozen_mantissa_upper_bounds :
    Real.log (24964 / 15625 : ℝ) ≤ 468563 / 1000000 ∧
    Real.log (56169 / 31250 : ℝ) ≤ 586346 / 1000000 ∧
    Real.log (6241 / 5000 : ℝ) ≤ 221703 / 1000000 ∧
    Real.log (305809 / 250000 : ℝ) ≤ 201500 / 1000000 ∧
    Real.log (505521 / 500000 : ℝ) ≤ 10982 / 1000000 := by
  constructor
  · apply log_le_of_four_term_certificate <;> norm_num [poly, remBound]
  constructor
  · apply log_le_of_four_term_certificate <;> norm_num [poly, remBound]
  constructor
  · apply log_le_of_four_term_certificate <;> norm_num [poly, remBound]
  constructor
  · apply log_le_of_four_term_certificate <;> norm_num [poly, remBound]
  · apply log_le_of_four_term_certificate <;> norm_num [poly, remBound]

/-- Range reduction for a positive argument written as `x / 2^k`.
The denominator can have any natural exponent.  This is the direction
needed for the radius logarithms: the lower bound on `log 2` is multiplied
by the nonpositive coefficient `-k`. -/
theorem scaled_log_upper (x : ℝ) (k : ℕ)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    Real.log (x / (2 : ℝ)^k) ≤
      poly ((x - 1) / (x + 1)) + remBound ((x - 1) / (x + 1)) -
        (k : ℝ) * (693134 / 1000000 : ℝ) := by
  have hx : x ≠ 0 := by linarith
  have hp : (2 : ℝ)^k ≠ 0 := by positivity
  have hlog := (log_bounds_for_x x hx1 hx2).2
  have h2 := log_two_bounds.1
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h2 hk
  rw [Real.log_div hx hp, Real.log_pow]
  linarith

/-- The same range reduction starting from any proved mantissa upper
bound.  This version directly composes with
`frozen_mantissa_upper_bounds`. -/
theorem scaled_log_upper_of_mantissa (x upper : ℝ) (k : ℕ)
    (hx : x ≠ 0) (hupper : Real.log x ≤ upper) :
    Real.log (x / (2 : ℝ)^k) ≤
      upper - (k : ℝ) * (693134 / 1000000 : ℝ) := by
  have hp : (2 : ℝ)^k ≠ 0 := by positivity
  have hk : 0 ≤ (k : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left log_two_bounds.1 hk
  rw [Real.log_div hx hp, Real.log_pow]
  linarith

end
end KTheta.H1LogEnclosures
