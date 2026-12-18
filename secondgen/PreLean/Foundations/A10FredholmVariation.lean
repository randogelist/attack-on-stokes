/-!
# A10 — Fredholm determinant first variation

The required full theorem is for trace-class operator families and the
ordinary Fredholm determinant. The finite-dimensional Jacobi formula is
the first formalization layer. Hilbert-Schmidt operators require det_2
and its correction term; they must not be silently treated as
trace-class.

The pinned Mathlib source tree has not yet been shown to expose the
needed Fredholm determinant API. This module is therefore a contract
boundary only; it introduces no determinant constant, axiom, or
theorem-shaped placeholder.
-/

namespace Secondgen.Foundations.A10

/-- The auxiliary scalar parameter used in determinant first variation. -/
abbrev Coupling := ℝ

end Secondgen.Foundations.A10
