import Mathlib

/-!
Internal, uncompiled finite arithmetic candidate for the frozen KTheta H1
paper-energy upper estimate. The output is an inequality between explicitly
defined rational numbers. It does NOT prove that these rationals bound the
real logarithms, nor that the finite energy equals the actual comparison
integral, nor the global or tail potential caps. No Lean execution occurred.

The four-term truncation corresponds to 2 Σ_(k=0)^3 t^(2k+1)/(2k+1).
The proposed upper remainder is 2 t^9 / (9(1-t^2)), to be separately justified
for t ∈ [0,1). Values below are the exact frozen masses and radii after
q_j = r_j^2/4 = 2^(-k_j) m_j with 1 ≤ m_j < 2. The zero-mass first radius
does not contribute to the finite expression.
-/

namespace KTheta.ComparisonUpperRational

def atanhLower4 (x : ℚ) : ℚ :=
  let t := (x - 1) / (x + 1)
  2 * (t + t^3/3 + t^5/5 + t^7/7)

def atanhUpper4 (x : ℚ) : ℚ :=
  let t := (x - 1) / (x + 1)
  atanhLower4 x + 2*t^9/(9*(1-t^2))

/-- Proposed rational upper bound; its real-log semantics is not asserted. -/
def candidateUpper : ℚ :=
  -(21/400 : ℚ) + (45/16) * atanhUpper4 2 -
    (9/8) * atanhLower4 (3/2) +
    (24550554191/250000000000) * (atanhUpper4 (24964/15625) - 8*atanhLower4 2) +
    (872835447/8000000000) * (atanhUpper4 (56169/31250) - 7*atanhLower4 2) +
    (6393751821/62500000000) * (atanhUpper4 (24964/15625) - 6*atanhLower4 2) +
    (86035778901/1000000000000) * (atanhUpper4 (6241/5000) - 5*atanhLower4 2) +
    (17165136957/250000000000) * (atanhUpper4 (56169/31250) - 5*atanhLower4 2) +
    (10044483507/200000000000) * (atanhUpper4 (305809/250000) - 4*atanhLower4 2) +
    (6448178121/200000000000) * (atanhUpper4 (24964/15625) - 4*atanhLower4 2) +
    (183113/12500000) * (atanhUpper4 (505521/500000) - 3*atanhLower4 2) +
    (271162089/250000000000) * (atanhUpper4 (6241/5000) - 3*atanhLower4 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- Entirely finite rational sign: independent of any logarithm semantics. -/
theorem candidateUpper_margin :
    candidateUpper + (1/1000000 : ℚ) < -(6131/10000 : ℚ) := by
  norm_num [candidateUpper, atanhLower4, atanhUpper4]

end KTheta.ComparisonUpperRational
