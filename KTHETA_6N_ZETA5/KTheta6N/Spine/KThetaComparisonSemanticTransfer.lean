import Mathlib

/-!
Internal finite sign/interval transfer for the frozen comparison scalar.
Uncompiled; this proves no analytic identity or irrationality.
The nine variables q j are intended as log(r_(j+1)^2/4).
The needed upper bounds are deliberately explicit hypotheses: their analytic
construction and connection to actual comparison energy are separate.
-/

namespace KTheta.ComparisonSemanticTransfer
noncomputable section

def paperScalar (L2 L32 : ℝ) (q : Fin 9 → ℝ) : ℝ :=
  -(21/400 : ℝ) + (45/16)*L2 - (9/8)*L32 +
    (24550554191/250000000000 : ℝ) * q 0 +
    (872835447/8000000000 : ℝ) * q 1 +
    (6393751821/62500000000 : ℝ) * q 2 +
    (86035778901/1000000000000 : ℝ) * q 3 +
    (17165136957/250000000000 : ℝ) * q 4 +
    (10044483507/200000000000 : ℝ) * q 5 +
    (6448178121/200000000000 : ℝ) * q 6 +
    (183113/12500000 : ℝ) * q 7 +
    (271162089/250000000000 : ℝ) * q 8

def intervalUpper (lower2 upper2 lower32 : ℝ) (upper : Fin 9 → ℝ) : ℝ :=
  -(21/400 : ℝ) + (45/16)*upper2 - (9/8)*lower32 +
    (24550554191/250000000000 : ℝ) * (upper 0 - 8*lower2) +
    (872835447/8000000000 : ℝ) * (upper 1 - 7*lower2) +
    (6393751821/62500000000 : ℝ) * (upper 2 - 6*lower2) +
    (86035778901/1000000000000 : ℝ) * (upper 3 - 5*lower2) +
    (17165136957/250000000000 : ℝ) * (upper 4 - 5*lower2) +
    (10044483507/200000000000 : ℝ) * (upper 5 - 4*lower2) +
    (6448178121/200000000000 : ℝ) * (upper 6 - 4*lower2) +
    (183113/12500000 : ℝ) * (upper 7 - 3*lower2) +
    (271162089/250000000000 : ℝ) * (upper 8 - 3*lower2)

/-- The finite certificate uses upper bounds only with nonnegative coefficients. -/
theorem paperScalar_le_intervalUpper
    (L2 L32 lower2 upper2 lower32 : ℝ) (q upper : Fin 9 → ℝ)
    (hL2 : L2 ≤ upper2) (hL32 : lower32 ≤ L32)
    (h0 : q 0 ≤ upper 0 - 8*lower2)
    (h1 : q 1 ≤ upper 1 - 7*lower2)
    (h2 : q 2 ≤ upper 2 - 6*lower2)
    (h3 : q 3 ≤ upper 3 - 5*lower2)
    (h4 : q 4 ≤ upper 4 - 5*lower2)
    (h5 : q 5 ≤ upper 5 - 4*lower2)
    (h6 : q 6 ≤ upper 6 - 4*lower2)
    (h7 : q 7 ≤ upper 7 - 3*lower2)
    (h8 : q 8 ≤ upper 8 - 3*lower2)
    : paperScalar L2 L32 q ≤ intervalUpper lower2 upper2 lower32 upper := by
  dsimp [paperScalar, intervalUpper]
  linarith

end
end KTheta.ComparisonSemanticTransfer
