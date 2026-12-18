import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A4 — Dirichlet-series derivative expansion

The exact generic theorem is re-exported from the pinned Mathlib LSeries
source. The zeta specialization requires a separate identification of
riemannZeta with the constant-one LSeries on Re(s)>1.
-/

noncomputable section

namespace Secondgen.Foundations.A4

def logCoefficient (a : ℕ → ℂ) (m : ℕ) : ℕ → ℂ :=
  fun n => (LSeries.logMul^[m] a) n

structure DirichletJetSummability (a : ℕ → ℂ) (σ : ℝ) (M : ℕ) where
  weightedSummable :
    ∀ m ≤ M, Summable (fun n : ℕ =>
      ‖a n‖ * (Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-σ))

/-- Exact pinned Mathlib derivative theorem for an L-series. -/
theorem lseries_iteratedDeriv
    (a : ℕ → ℂ) (m : ℕ) {s : ℂ}
    (h : LSeries.abscissaOfAbsConv a < s.re) :
    iteratedDeriv m (LSeries a) s =
      (-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] a) s :=
  LSeries_iteratedDeriv m h

/-- Coefficient identity needed for the constant-one zeta adapter.
The proof is by induction on m using the definition of logMul. -/
def ConstantOneLogCoefficientTarget (m : ℕ) : Prop :=
  ∀ n : ℕ,
    (LSeries.logMul^[m] (fun _ : ℕ => (1 : ℂ))) n =
      (Complex.log (n : ℂ)) ^ m

end Secondgen.Foundations.A4
