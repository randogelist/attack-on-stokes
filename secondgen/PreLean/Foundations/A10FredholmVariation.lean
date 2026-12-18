import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# A10 — Fredholm determinant first variation

The first formalization layer is the finite-dimensional Jacobi identity
at the identity matrix. The trace-class Fredholm determinant theorem is
a later analytic extension and must not be conflated with this layer.
-/

namespace Secondgen.Foundations.A10

/-- The finite-dimensional determinant curve associated with K. -/
def determinantCurve {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  Matrix.det (1 + t • K)

/-- Finite-dimensional Jacobi first-variation target at t=0:
the derivative of det(I+tK) is trace(K). -/
def JacobiAtIdentity {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  HasDerivAt (determinantCurve K) (Matrix.trace K) 0

/- The trace-class Fredholm extension is intentionally not encoded
as an unconstrained placeholder. Its exact theorem requires a verified
trace-class determinant implementation and trace-norm calculus. -/

end Secondgen.Foundations.A10
