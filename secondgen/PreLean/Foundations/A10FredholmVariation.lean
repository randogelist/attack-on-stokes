import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# A10 — Fredholm determinant first variation

The first formalization layer is a finite-dimensional Jacobi identity.
The determinant and trace maps are explicit parameters at this boundary;
their pinned Matrix adapters are proved in a separate adapter module.
The trace-class Fredholm extension remains a distinct analytic problem.
-/

namespace Secondgen.Foundations.A10

def determinantCurve {n : ℕ}
    (determinant : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  determinant (1 + t • K)

def JacobiAtIdentity {n : ℕ}
    (determinant trace : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  HasDerivAt (determinantCurve determinant K) (trace K) 0

end Secondgen.Foundations.A10
