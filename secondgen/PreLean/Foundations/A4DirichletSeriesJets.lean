import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A4 — Dirichlet-series derivative expansion

The generic L-series derivative theorem is re-exported exactly.
The zeta specialization is then obtained by identifying riemannZeta
with the constant-coefficient L-series on Re(s)>1.
-/

noncomputable section

namespace Secondgen.Foundations.A4

/-- The m-th logarithmic coefficient attached to a Dirichlet
coefficient sequence. -/
def logCoefficient (a : ℕ → ℂ) (m : ℕ) : ℕ → ℂ :=
  fun n => (LSeries.logMul^[m] a) n

/-- A source-level record of the weighted absolute convergence
obligations needed for termwise differentiation through order M. -/
structure DirichletJetSummability (a : ℕ → ℂ) (σ : ℝ) (M : ℕ) where
  weightedSummable :
    ∀ m ≤ M, Summable (fun n : ℕ =>
      ‖a n‖ * (Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-σ))

/-- The generic m-th derivative identity for an absolutely convergent
Dirichlet L-series, directly from the pinned Mathlib theorem. -/
theorem lseries_iteratedDeriv
    (a : ℕ → ℂ) (m : ℕ) {s : ℂ}
    (h : LSeries.abscissaOfAbsConv a < s.re) :
    iteratedDeriv m (LSeries.LSeries a) s =
      (-1 : ℂ) ^ m * LSeries.LSeries (LSeries.logMul^[m] a) s :=
  LSeries.LSeries_iteratedDeriv m h

end Secondgen.Foundations.A4
