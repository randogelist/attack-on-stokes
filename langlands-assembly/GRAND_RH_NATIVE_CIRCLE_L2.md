# Native normalized circle and weighted arithmetic L² closure

The previous transport request f1420444 failed at line 53 with a single
complex-real coercion goal. The correction rewrites the product through
Complex.ofReal_mul and Complex.ofReal_re before ring; it does not change
the theorem or assumptions.

New module: LanglandsAssembly.GrandRHNativeCircle.

For c_k=T_pi,k and b>1 write a_k=c_k/b^k.
WeightedL2 means sum |a_k|² is finite for every b>1. WeightedL1 gives L²
because each |a_k| is at most the L1 mass, so the squared terms are
dominated by that mass times the original L1 sequence. Conversely each
|a_k|² is at most its nonnegative L² sum S, and |a_k| <= 1+S gives the
subexponential bound |c_k| <= (1+S)b^k. Together with the previous
geometric comparison this derives WeightedL2 iff WeightedL1 iff
Subexponential iff PositiveToeplitz. No new arithmetic assumption is
discharged; the universal square-summability condition is still the
RH-level frontier under the specified analytic bridges.

The concrete circle base is pushforward of Mathlib's normalized
AddCircle(1) Haar probability measure by the first Fourier character.
Its powers are integer Fourier characters, and the conjugate mixed
moments follow from Fourier addition, conjugation and Haar cancellation
of nonzero characters. This constructs CircleFourierBase rather than
assuming an inhabitant. The exact density Fourier exchange
(measurability and termwise integration) remains an ordinary explicit
provider; it is not claimed to have been discharged. No Herglotz
existence axiom is added.

The completed-zero capstone is
 GRAND_RH_COMPLETED_FROM_WEIGHTED_L2
with explicit ExactCompletedCoverage, ExponentialTail, TaylorObstruction
and AutomorphicWeightedL2. The converse additionally consumes the prior
NoRightZeroTaylorControl and CompletedRightExactness. Neither concrete
all-automorphic coverage nor the universal weighted L2 estimate is
proved. No new custom global axiom or sorry.

The existing GrandRHArithmeticSkeletonAudit target imports this module.
Lean 4.33.0 and all dependency pins are unchanged. Work-check only on
the assigned E-01 worker. The new source remains unverified until the
matching native build and theorem-level audit are observed.
