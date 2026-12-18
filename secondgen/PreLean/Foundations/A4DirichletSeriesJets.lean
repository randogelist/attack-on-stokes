import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A4 — Dirichlet-series derivative expansion

The pinned Mathlib LSeries derivative theorem is the intended generic
engine. The zeta specialization is recorded in
secondgen/PreLean/GP_ZETA_LSERIES_BRIDGE.md. This module deliberately
does not duplicate that analytic proof before its exact theorem signature
has been checked against the pinned source.
-/

noncomputable section

namespace Secondgen.Foundations.A4

/-- The m-th logarithmic coefficient attached to a Dirichlet
coefficient sequence. The n=0 convention is handled by LSeries.term. -/
def logCoefficient (a : ℕ → ℂ) (m : ℕ) : ℕ → ℂ :=
  fun n => a n * (-(Complex.log (n : ℂ))) ^ m

/-- A source-level record of the weighted absolute convergence
obligations needed for termwise differentiation through order M. -/
structure DirichletJetSummability (a : ℕ → ℂ) (σ : ℝ) (M : ℕ) where
  weightedSummable :
    ∀ m ≤ M, Summable (fun n : ℕ =>
      ‖a n‖ * (Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-σ))

end Secondgen.Foundations.A4
