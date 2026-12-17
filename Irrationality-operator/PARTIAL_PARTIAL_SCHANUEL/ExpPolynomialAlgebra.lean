import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel

open Polynomial

/-- The coefficient operator induced by d/dw - m on p(w) exp(j*w). -/
def expFrequencyStep (j m : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  p.derivative + Polynomial.C ((j : ℂ) - (m : ℂ)) * p

/-- At the top frequency, one elimination step is ordinary polynomial
differentiation. -/
@[simp] theorem expFrequencyStep_top (m : ℕ) (p : Polynomial ℂ) :
    expFrequencyStep m m p = p.derivative := by
  simp [expFrequencyStep]

/-- The ordinary derivative iterated more often than the polynomial
degree is zero (pinned Mathlib 4.33 theorem). -/
theorem iterate_derivative_kills (p : Polynomial ℂ) :
    (Polynomial.derivative^[p.natDegree + 1]) p = 0 := by
  apply Polynomial.iterate_derivative_eq_zero
  omega

/-- Exact degree preservation for a lower-frequency coefficient operator.
This is the algebraic core used to prove the transformed coefficient
remains nonzero. -/
def LowerFrequencyStepDegree : Prop :=
  ∀ (j m : ℕ), j < m → ∀ p : Polynomial ℂ, p ≠ 0 →
    (expFrequencyStep j m p).natDegree = p.natDegree

/-- The finite-support exponential-polynomial independence theorem,
separated as a proof obligation from its analytic use. -/
def ExpPolynomialIndependence : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ → Polynomial ℂ),
    (∀ j ∈ S, p j ≠ 0) → S.Nonempty →
    ¬ ∀ w : ℂ,
      (∑ j ∈ S, (p j).eval w * Complex.exp ((j : ℂ) * w)) = 0

end NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel
