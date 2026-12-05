# GRAND_RH historical axiom transport

Branch langlands-angle; this is an extension of the existing
GrandRHArithmeticSkeletonAudit target, not a project-goal or provider-pin change.
Native compilation and theorem-level audit are pending for this revision.

## Historical inputs

The existing ATierableAxiomEndpoints registry is imported, not duplicated.
The HVR route consumes hvrBernsteinEndpoint (variation_one).
The spectral route consumes principalAHVRPNTEndpoint as a principal anchor
with an explicit per-automorphic-datum lift. The principal comparison
REGISTERED_PRINCIPAL_ANCHOR consumes qqrhEndpoint and the HXY equivalences.
It is conditional: QQRHIdentification contains the actual allSlope assertion.
AHVR, HVRPositiveResolvent, Cayley, Dirichlet and selected Dedekind axioms are
retained in their original registry, but are not claimed to be dependencies
of the new capstones. No broader scope is attributed to the old axioms.

## Arithmetic route

For b=1/r>1 and c_k=T_pi,k, put a_k=c_k/b^k.
The finite Hermitian form on a finite support S is
  M sum_i |x_i|² + 2 Re sum_{i<j} conj(x_i) a_{j-i} x_j.
HVRTransfer asks for a uniform lower bound on the second term by
  -M V(|S|) sum_i |x_i|².
The historical V(N)=1 gives Toeplitz positivity. The {0,k} restriction is
the 2x2 form M(|x|²+|y|²)+2 Re(conj(x) a_k y).
Testing x=a_k,y=-|a_k| proves |a_k|<=M. The converse follows by
Cauchy–Schwarz and M(|x|-|y|)²>=0. Hence PositivePairs iff Subexponential,
including k=0 by enlargement of the bound.
Full Toeplitz -> pairs is derived, not a stored implication. The full
converse (subexponential -> full Toeplitz via weighted l1 diagonal
dominance) is not formalized in this revision.

CircleMomentWitness gives actual positive finite measures on the complex
unit circle; the general Herglotz representation is an external
HerglotzProvider argument. The finite moment bound follows from the
norm-of-integral estimate. The unitary-orbit receiving lemma uses a genuine
complex linear isometry equivalence and the Cauchy–Schwarz inequality.
Constructing multiplication on L²(circle,measure), the analytic resolvent
identity and the Herglotz theorem are not claimed native here.

## Correct completed-zero target

CompletedData explicitly supplies the pole-removed completion, strip
localization, right-half readout in the standard L-function and the
contragredient zero reflection. Do not equate every left-half zero of an
uncompleted L-function with a nontrivial completed zero. ExactCompletedCoverage
must match the complete all-number-field, all-positive-degree unitary
cuspidal category. No concrete universal provider is claimed.
The main conditional capstone requires this coverage, ExponentialTail,
TaylorObstruction, and AutomorphicHVRTransfer over the historical HVR.
The previous uncompleted target is preserved, not redefined.

## Alternative AHVRPNT–PLSI route

At b=1,t=0 the divisor integral of
  P_(1-alpha)(-gamma) = (1-alpha)/(pi*((1-alpha)^2+gamma^2))
is split into critical-line and off-line contributions. Under explicit
integrability and strip assumptions every off-line zero has positive
contribution by positive atom mass. Equality of full and line responses
forces the critical line, and the existing PLSI harness gives conservation.
AHVRPNTHeightOneLift requires actual per-datum endpoint objects with a
principal specialization, exact prime statistic readout at s=3/2, and
line readout. Full reconstruction from that same finite prime statistic
is a separate analytical hypothesis, with archimedean/pole correction
data explicit. Uniqueness of scalar limits yields the match. The
principal AHVRPNT endpoint by itself does not imply this new lift.

## Work and evidence

All unresolved conditions are explicit arguments; no new custom axiom
declares universal RH, HVR transfer or the height-one match. Reused
historical axioms are intentionally visible in the selected-root audit.
Neither a real automorphic universe, the uniform HVR bound nor full
AHVRPNT–PLSI matching has been proved. A native work pass would check
only this conditional receiving spine, not GRAND_RH unconditionally.

Focused target remains
  +LanglandsAssembly.GrandRHArithmeticSkeletonAudit:leanArts
on the explicitly assigned worker leaner-e-01, with Lean 4.33.0 and
unchanged Mathlib/dependency pins. The existing eight axiom checks are
retained and twelve new theorem-level checks are appended.
