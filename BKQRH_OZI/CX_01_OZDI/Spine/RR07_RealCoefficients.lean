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

private theorem rr_pow_im_zero (z : ℂ) (hz : z.im = 0) (m : ℕ) :
    (z ^ m).im = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Complex.mul_im, ih, hz]; ring

theorem rr_real_coefficients (hj : RRRealJet) : RRRealCoefficients := by
  intro p n
  unfold coefficient
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hl : (-((Real.log ((n : ℝ) + 1) : ℝ) : ℂ)).im = 0 := by simp
  have hp := rr_pow_im_zero _ hl i.2
  have hb : ((n : ℂ) + 1).im = 0 := by simp
  have hd := rr_pow_im_zero _ hb (2 * i.1 + 3)
  push_cast
  rw [Complex.div_im, Complex.mul_im, rr_gradient_real hj p i, hp, hd]
  ring
end CX01OZDI
