import CX_01_OZDI.Spine.RR08_NativeJet

noncomputable section
namespace CX01OZDI

-- Use the entire sinc normalization, with the removable value at zero.
def rrSine (z : ℂ) : ℂ :=
  if z = 0 then 1 else
    Complex.sin ((Real.pi : ℂ) * Complex.sqrt z) /
      ((Real.pi : ℂ) * Complex.sqrt z)

-- Root-independent normalization: sin(w)/w is even.
theorem rr_sinc_neg (w : ℂ) :
    Complex.sin (-w) / (-w) = Complex.sin w / w := by
  rw [Complex.sin_neg, neg_div_neg_eq]

-- Separate the branch-sensitive square-root API from the receiver.
theorem rr_sine_nonzero_of_root (z w : ℂ)
    (hz : 0 < z.im) (hw : w ^ 2 = z)
    (hzero : Complex.sin ((Real.pi : ℂ) * w) = 0 →
      ∃ n : ℤ, w = (n : ℂ)) :
    Complex.sin ((Real.pi : ℂ) * w) /
      ((Real.pi : ℂ) * w) ≠ 0 := by
  have hw0 : w ≠ 0 := by
    intro h
    subst w
    have hwz : (0 : ℂ) = z := by simpa using hw
    rw [← hwz] at hz
    simp at hz
  have hs : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := hzero h
    rw [hn] at hw
    have hi := congrArg Complex.im hw
    simp [pow_two, Complex.mul_im] at hi
    linarith
  exact div_ne_zero hs (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hw0)

end CX01OZDI
