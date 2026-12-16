import CX_01_OZDI.Spine.RR06_Reflection

noncomputable section
namespace CX01OZDI
open scoped BigOperators

def RRRealJet : Prop := ∀ i : Index, (OZDI.jet i).im = 0

-- Candidate: real values form a subalgebra containing the rational constants.
theorem rr_eval_real (hj : RRRealJet) (p : Poly) : (evalP p).im = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalP]
  | add p q hp hq => rw [map_add, Complex.add_im, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, Complex.mul_im, hp]
    have hi : (evalP (MvPolynomial.X i)).im = 0 := by
      simpa [evalP] using hj i
    rw [hi]
    ring

theorem rr_gradient_real (hj : RRRealJet) (p : Poly) (i : Index) :
    (gradient p i).im = 0 := rr_eval_real hj _

theorem rr_real_coefficients (hj : RRRealJet) : RRRealCoefficients := by
  intro p n
  unfold coefficient
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hnum : (gradient p i *
      (((-Real.log ((n : ℝ) + 1)) ^ i.2 : ℝ) : ℂ)).im = 0 := by
    simp [Complex.mul_im, rr_gradient_real hj p i]
  have hden : ((((n : ℂ) + 1) ^ (2 * i.1 + 3))).im = 0 := by
    have he : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast <;> rfl
    rw [he, ← Complex.ofReal_pow]
    simp
  simp [Complex.div_im, hnum, hden]
end CX01OZDI
