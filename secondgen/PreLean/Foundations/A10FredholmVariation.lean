import Mathlib.Data.Matrix.Basic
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

/-- Jacobi's first-variation identity at the identity matrix.
This is the exact finite-dimensional endpoint to formalize first. -/
def JacobiAtIdentity {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  HasDerivAt (determinantCurve K) (Matrix.trace K) 0

/-- Trace-class Fredholm first variation, stated as a provider interface.
The trace-class determinant implementation is not assumed to exist in
the pinned Mathlib package. -/
structure FredholmVariationContract (H : Type*) where
  Operator : Type*
  determinant : Operator → ℂ
  logDerivative : Operator → Operator
  firstVariation : Prop

end Secondgen.Foundations.A10
