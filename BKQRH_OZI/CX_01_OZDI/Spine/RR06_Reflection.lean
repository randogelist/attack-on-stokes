import CX_01_OZDI.Spine.RR05_DualCancellation

noncomputable section
namespace CX01OZDI

-- Candidate: conjugation fixes a complex number with zero imaginary part.
theorem rr_star_coefficient (hr : RRRealCoefficients) (p : Poly) (n : ℕ) :
    star (coefficient p n) = coefficient p n := by
  apply Complex.ext <;> simp [Complex.star_def, hr p n]

-- Continuous conjugation commutes with tsum, including its nonsummable convention.
theorem rr_functional_reflection (hr : RRRealCoefficients) (p : Poly) (z : ℂ) :
    reflect (PFunctional p) z = PFunctional p z := by
  unfold reflect PFunctional
  rw [star_tsum]
  apply tsum_congr
  intro n
  simp [star_div, star_sub, star_pow, rr_star_coefficient hr p n]

end CX01OZDI
