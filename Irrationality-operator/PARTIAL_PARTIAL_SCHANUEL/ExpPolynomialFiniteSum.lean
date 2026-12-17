import Mathlib.Analysis.Calculus.Deriv.Add
import PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel

/-- Finite exponential polynomial with natural-number frequencies. -/
def expPolynomialSum (S : Finset ℕ) (p : ℕ → Polynomial ℂ) : ℂ → ℂ :=
  fun w => ∑ j ∈ S, (p j).eval w * Complex.exp ((j : ℂ) * w)

/-- The derivative of a finite exponential polynomial is the finite sum
of the individual frequency derivatives. -/
theorem deriv_expPolynomialSum (S : Finset ℕ)
    (p : ℕ → Polynomial ℂ) (w : ℂ) :
    deriv (expPolynomialSum S p) w =
      ∑ j ∈ S,
        ((p j).derivative.eval w * Complex.exp ((j : ℂ) * w) +
          (p j).eval w *
            (Complex.exp ((j : ℂ) * w) * (j : ℂ))) := by
  classical
  unfold expPolynomialSum
  rw [deriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    change deriv ((fun z : ℂ => (p j).eval z) *
      (fun z : ℂ => Complex.exp ((j : ℂ) * z))) w = _
    rw [deriv_mul]
    · simp [deriv_exp, deriv_const_mul]
    · exact (p j).differentiableAt_eval
    · fun_prop
  · intro j hj
    exact (p j).differentiableAt_eval.mul (by fun_prop)

/-- One application of d/dw-m acts termwise on a finite exponential
polynomial. This is the finite-sum operator bridge. -/
theorem deriv_sub_frequency_expPolynomialSum
    (S : Finset ℕ) (p : ℕ → Polynomial ℂ) (m : ℕ) (w : ℂ) :
    deriv (expPolynomialSum S p) w -
      (m : ℂ) * expPolynomialSum S p w =
      ∑ j ∈ S,
        (expFrequencyStep j m (p j)).eval w *
          Complex.exp ((j : ℂ) * w) := by
  rw [deriv_expPolynomialSum]
  simp [expPolynomialSum, expFrequencyStep, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum,
    Finset.sum_sub_distrib, mul_add, mul_comm, mul_left_comm, mul_assoc]
  ring

end NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel
