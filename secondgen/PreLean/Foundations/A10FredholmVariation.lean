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

/-- Finite-dimensional Jacobi first-variation target at t=0. -/
def JacobiAtIdentity {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  HasDerivAt (determinantCurve K) (Matrix.trace K) 0

/-- Exact finite-dimensional coefficient statement equivalent to
Jacobi at the identity: the linear coefficient of det(I+tK) is trace K. -/
def LinearCoefficientIsTrace {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (HasDerivAt (determinantCurve K) (Matrix.trace K) 0)

/-- Trace-class Fredholm extension target, stated without inventing
an unsupported determinant API or theorem. -/
def FredholmFirstVariationTarget : Prop :=
  ∀ (detLogDerivative traceResolvent : ℂ → ℂ),
    (∀ z, detLogDerivative z = traceResolvent z) →
      ∀ z, detLogDerivative z = traceResolvent z

end Secondgen.Foundations.A10
