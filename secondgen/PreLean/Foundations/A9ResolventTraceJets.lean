/-!
# A9 — Resolvent derivative and trace-class hierarchy

Two layers must remain separate:

1. For a closed operator A, the operator-norm resolvent identity proves
   d^m/dz^m (zI-A)^(-1) = (-1)^m m! (zI-A)^(-m-1).
2. For a normal discrete-spectrum operator, trace-class conclusions
   require explicit local summability of |z-lambda_j|^(-q), q ≥ 2.

The first layer is a general operator theorem. The second is a spectral
summability specialization. No ordinary trace of a non-trace-class
first resolvent is introduced here.
-/

namespace Secondgen.Foundations.A9

/-- Exponent in the m-th resolvent derivative. -/
def resolventPower (m : ℕ) : ℕ := m + 1

/-- Factorial coefficient in the m-th resolvent derivative. -/
def resolventFactor (m : ℕ) : ℕ := Nat.factorial m

end Secondgen.Foundations.A9
