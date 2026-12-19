import OZDI_asym.FixedOrderZero
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Finite coincidences with a rational function

Apply the order-zero theorem to the polynomial q(T) X - p(T).
Evaluation at X = 0 and X = 1 shows that this test is nonzero.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddSpecialisation

open MvPolynomial

theorem finite_quotient (p q : Polynomial ℂ) (hq : q ≠ 0) :
    {r : ℕ | q.eval (r : ℂ) ≠ 0 ∧ riemannZeta ((2 * r + 3 : ℕ) : ℂ) =
      p.eval (r : ℂ) / q.eval (r : ℂ)}.Finite := by
  let P : MvPolynomial (Fin 1) (Polynomial ℂ) := X 0 * C q - C p
  have hp : P ≠ 0 := by
    intro h
    have h₀ := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : Polynomial ℂ))) h
    have h₁ := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (1 : Polynomial ℂ))) h
    simp only [P, map_sub, map_mul, eval_C, eval_X, map_zero, zero_mul, one_mul] at h₀ h₁
    exact hq ((sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₀).symm)
  refine (OZDI_FIXED_ORDER_ZERO_finite 0 P hp).subset ?_
  intro r hr
  obtain ⟨hn, he⟩ := hr
  simp only [Set.mem_setOf_eq, P, map_sub, map_mul, eval₂Hom_C, eval₂Hom_X',
    Polynomial.coe_evalRingHom]
  exact sub_eq_zero.mpr ((eq_div_iff hn).mp he)

end Secondgen.Admission.OZDIAsym.OddSpecialisation

end
