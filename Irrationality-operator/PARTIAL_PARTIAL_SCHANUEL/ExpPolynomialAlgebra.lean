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
theorem deriv_expFrequency_base (j : ℕ) (p : Polynomial ℂ) (w : ℂ) :
    deriv (fun z : ℂ => p.eval z * Complex.exp ((j : ℂ) * z)) w =
      p.derivative.eval w * Complex.exp ((j : ℂ) * w) +
        p.eval w * (Complex.exp ((j : ℂ) * w) * (j : ℂ)) := by
  change deriv ((fun z : ℂ => p.eval z) *
    (fun z : ℂ => Complex.exp ((j : ℂ) * z))) w = _
  rw [deriv_mul]
  · have he : HasDerivAt
        (fun z : ℂ => Complex.exp ((j : ℂ) * z))
        (Complex.exp ((j : ℂ) * w) * (j : ℂ)) w := by
      convert (Complex.hasDerivAt_exp ((j : ℂ) * w)).comp w
        (hasDerivAt_const_mul (j : ℂ)) using 1 <;> ring
    have hp : deriv (fun z : ℂ => p.eval z) w = p.derivative.eval w :=
      (p.hasDerivAt w).deriv
    rw [hp, he.deriv]
    ring
  · fun_prop
  · fun_prop

/-- The operator d/dw-m acts on one frequency term by expFrequencyStep. -/
theorem deriv_expFrequency (j m : ℕ) (p : Polynomial ℂ) (w : ℂ) :
    deriv (fun z : ℂ => p.eval z * Complex.exp ((j : ℂ) * z)) w
      - (m : ℂ) * (p.eval w * Complex.exp ((j : ℂ) * w))
      = (expFrequencyStep j m p).eval w * Complex.exp ((j : ℂ) * w) := by
  rw [deriv_expFrequency_base]
  simp [expFrequencyStep, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, mul_add, mul_comm, mul_left_comm, mul_assoc]
  ring

/-- Finite-support exponential-polynomial independence, retained as an
explicit theorem target. It is not asserted as proved in this module. -/
def ExpPolynomialIndependence : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ → Polynomial ℂ),
    (∀ j ∈ S, p j ≠ 0) → S.Nonempty →
    ¬ ∀ w : ℂ,
      (∑ j ∈ S, (p j).eval w * Complex.exp ((j : ℂ) * w)) = 0

end NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel
