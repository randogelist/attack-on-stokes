import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel

open Polynomial

/-- Coefficient transformation induced by d/dw - m on p(w) exp(j*w). -/
def expFrequencyStep (j m : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  p.derivative + Polynomial.C ((j : ℂ) - (m : ℂ)) * p

@[simp] theorem expFrequencyStep_top (m : ℕ) (p : Polynomial ℂ) :
    expFrequencyStep m m p = p.derivative := by
  simp [expFrequencyStep]

/-- Polynomial-exponential term derivative. -/
theorem hasDerivAt_expFrequency (j : ℕ) (p : Polynomial ℂ) (w : ℂ) :
    HasDerivAt
      (fun z : ℂ => Complex.exp ((j : ℂ) * z) * p.eval z)
      (Complex.exp ((j : ℂ) * w) *
        (p.derivative.eval w + (j : ℂ) * p.eval w)) w := by
  have hp : HasDerivAt (fun z : ℂ => p.eval z) (p.derivative.eval w) w :=
    p.hasDerivAt w
  have he : HasDerivAt (fun z : ℂ => Complex.exp ((j : ℂ) * z))
      (Complex.exp ((j : ℂ) * w) * (j : ℂ)) w := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_exp ((j : ℂ) * w)).comp w
        (hasDerivAt_const_mul (j : ℂ))
  simpa only [Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm, mul_add] using hp.mul he

/-- The operator d/dw-m acts on one frequency term by expFrequencyStep. -/
theorem deriv_expFrequency (j m : ℕ) (p : Polynomial ℂ) (w : ℂ) :
    deriv (fun z : ℂ => Complex.exp ((j : ℂ) * z) * p.eval z) w
      - (m : ℂ) * (p.eval w * Complex.exp ((j : ℂ) * w))
      = Complex.exp ((j : ℂ) * w) * (expFrequencyStep j m p).eval w := by
  have h := (hasDerivAt_expFrequency j p w).deriv
  rw [h]
  simp [expFrequencyStep, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, mul_add, mul_comm, mul_left_comm, mul_assoc]

/-- Finite-support exponential-polynomial independence, retained as an
explicit theorem target. It is not asserted as proved in this module. -/
def ExpPolynomialIndependence : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ → Polynomial ℂ),
    (∀ j ∈ S, p j ≠ 0) → S.Nonempty →
    ¬ ∀ w : ℂ,
      (∑ j ∈ S, (p j).eval w * Complex.exp ((j : ℂ) * w)) = 0

end NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel
