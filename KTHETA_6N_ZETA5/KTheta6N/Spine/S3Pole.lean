import KTheta6N.Spine.S2Identity

/-!
Candidate reduction for the positive-pole derivative identity.
This file has not been compiled or audited.  The factorial evaluation of the
finite product below remains an explicit hypothesis.
-/

open Polynomial Finset

namespace KTheta.SmallStep3.Pole

noncomputable section

/-- The signed pole derivative is a product over the other squared poles. -/
theorem pole_derivative_product (K a : ℕ) (ha : 1 ≤ a) (haK : a ≤ K) :
    (derivative (Apery.piPl (Apery.PlK K))).eval (a : ℚ) =
      ((-1 : ℚ)^K) *
        (∏ i ∈ (Icc 1 K).erase a, ((i : ℚ)^2 - (a : ℚ)^2)) *
        (-(2 * (a : ℚ))) := by
  have hj : a ∈ Icc 1 K := Finset.mem_Icc.mpr ⟨ha, haK⟩
  rw [Apery.piPl_PlK, derivative_C_mul, derivative_comp, eval_mul,
    eval_C, eval_mul, eval_comp]
  simp only [derivative_neg, derivative_X_pow, eval_neg, eval_mul, eval_C,
    eval_pow, eval_X]
  rw [Apery.eval_derivative_D hj]
  norm_num <;> ring

/-- Explicit remaining factorial evaluation needed to close the formula. -/
def SquaredPoleProductFormula (K : ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → a ≤ K →
    ((-1 : ℚ)^K) *
        (∏ i ∈ (Icc 1 K).erase a, ((i : ℚ)^2 - (a : ℚ)^2)) *
        (-(2 * (a : ℚ))) =
      ((-1 : ℚ)^(K-a)) * ((K+a).factorial : ℚ) *
        ((K-a).factorial : ℚ) / (a : ℚ)

theorem poleDerivativeFormula_of_squaredPoleProductFormula (K : ℕ)
    (h : SquaredPoleProductFormula K) :
    SmallStep2.Identity.PoleDerivativeFormula K := by
  intro a ha haK
  rw [pole_derivative_product K a ha haK]
  exact h a ha haK

end
end KTheta.SmallStep3.Pole
