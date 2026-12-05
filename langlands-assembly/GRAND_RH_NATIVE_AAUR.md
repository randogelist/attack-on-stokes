# Native arithmetic unitary resolvent (AAUR)

Branch langlands-angle. Prepared source; native verification pending.

The request for 484eb769 built GrandRHAxiomTransport on the assigned
native E-01 worker, then failed at the two natural-number gap injectivity
proofs in GrandRHFourierClosure. The correction ca0a2d0d exposes the two
subtraction equalities to omega. No mathematical statement changed.
The previous density request was in progress at the recorded inspection;
no unobserved diagnostics are claimed fixed.

For any finite positive circle moment witness P with measure mu, construct
the actual Hilbert space Lp C 2 mu. A unit-modulus AE measurable multiplier
preserves the Lp norm and defines a complex linear isometry. The coordinate
multiplier z has the conjugate multiplier as a right inverse on the
unit circle, so it is a surjective linear isometry (unitary). The
constant vector is the Lp class of z^0 and its kth orbit element is the
Lp class of z^k. The Mathlib L2 inner product is the integral of the
pointwise inner product. Thus <1,U^k 1> equals the kth positive arithmetic
moment, c_k/b^k for k>0. The k=0 moment is the measure mass.

AAUR requires such a Hilbert-space unitary-orbit representation for each
b>1. A supplied positive circle moment measure constructs this witness.
The converse needed for arithmetic growth follows by Cauchy-Schwarz
and norm preservation of the orbit, using the existing receiving lemma.
Combining with the native density candidate yields
 AAUR iff WeightedL2
without a separate external unitary-orbit construction premise.

The actual bounded operator B=w U satisfies ||B||<1 when ||w||<1.
Mathlib's geometric inverse theorem gives IsUnit(1-B) and
 sum_{k>=0} B^k = (1-B)^(-1).
Apply the continuous linear evaluation map at the constant vector,
followed by the inner product against the constant vector, to obtain
 sum_{k>=0} w^k integral z^k dmu(z)
   = <1,(I-wU)^(-1)1>.
For k>0 the coefficient is the original weighted arithmetic sequence.
No claim of a native proof of holomorphic dependence, or of any
automorphic arithmetic estimate, is made.

The capstone GRAND_RH_COMPLETED_FROM_AAUR is still conditional on
CompletedData, ExactCompletedCoverage, ExponentialTail,
TaylorObstruction and AutomorphicAAUR. The converse requires the
existing NoRightZeroTaylorControl and CompletedRightExactness.
A true automorphic universal realization and the arithmetic estimate
equivalent to Grand RH remain open. No new custom axiom or placeholder.

All new sources are added to the existing focused
GrandRHArithmeticSkeletonAudit:leanArts target. Same assigned native
worker leaner-e-01, exact Lean 4.33.0 and compatible pinned dependencies.
Native work check only; no final certification or provider-pin change.
