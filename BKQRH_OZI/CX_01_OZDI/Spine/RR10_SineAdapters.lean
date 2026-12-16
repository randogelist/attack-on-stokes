import CX_01_OZDI.Spine.RR09_SineFactor

noncomputable section
namespace CX01OZDI

-- Explicit API contracts; these are not axioms or proved native facts.
theorem rr_sine_upper_nonzero
    (hsq : ∀ z : ℂ, Complex.sqrt z ^ 2 = z)
    (hzs : ∀ w : ℂ, Complex.sin ((Real.pi : ℂ) * w) = 0 →
      ∃ n : ℤ, w = (n : ℂ)) :
    ∀ z : ℂ, 0 < z.im → rrSine z ≠ 0 := by
  intro z hz
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    simp at hz
  unfold rrSine
  rw [if_neg hz0]
  exact rr_sine_nonzero_of_root z (Complex.sqrt z) hz (hsq z)
    (hzs (Complex.sqrt z))

-- Root-sign independence permits conjugation without selecting a branch.
theorem rr_sinc_scaled_neg (w : ℂ) :
    Complex.sin ((Real.pi : ℂ) * (-w)) / ((Real.pi : ℂ) * (-w)) =
    Complex.sin ((Real.pi : ℂ) * w) / ((Real.pi : ℂ) * w) := by
  rw [mul_neg, rr_sinc_neg]

end CX01OZDI
