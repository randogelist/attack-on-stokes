# GOLDBACH_UNIFIED_SPECTRAL_CERTIFICATE — B-Tier derivation

Source baseline: 4bb7de39f1a7df5b17b095797325be25728eed9b. This local refinement preserves the existing
root MMSM/GGH goal and exact quarter-scale arithmetic definitions.
The previously audited conditional receiver at 08267f2695a693e44eaf9cca475af23b781c2f9d:
https://github.com/randogelist/test/actions/runs/47545651741/job/145753616519
The hypothesis-layer native check at 1535d868:
https://github.com/randogelist/test/actions/runs/47546648301/job/145756703708
Neither verifies these new modules.

## Canonical coverage

For any abstract U, construct Uhat as the tagged disjoint union of U.Object
and positive-modulus Dirichlet character data. Left tags keep their original
zero predicate. Right tags use literal primitive-character open-strip
LFunction zeros; nonprimitive tags have no marked zeros. DirichletCoverage
of Uhat follows by choosing the appropriate right tag.

UNIVERSAL_RH_PLUS(Uhat) is equivalent to UNIVERSAL_RH_PLUS(U) AND literal
PrimitiveDirichletGRH. If the original U already has DirichletCoverage,
the two RH assertions are equivalent. This constructs coverage of the
abstract extension, not proof of coverage of the original U or of RH.

## Joint certificate

Retain Q=floor(N^(1/4)), the actual singular series and signed minor integral.
Write H(N)=predictedTotal(N)=N*S(N)+I_N. Let z range over all tagged actual
zero occurrences in Uhat and one extra sentinel star. Set
d(z)=(Re(rho)-1/2)^2 for a genuine zero, and d(star)=0.

For eta,c>0 set

    K_N(z) = (H(N)-c*N^(3/4+eta))/(1+abs(H(N))) - N*d(z).

The certificate requires eta,c>0 and X such that K_N(z)>=0 for every even
N>=max(4,X) and every probe z. Lean uses the equivalent unnormalized slack

    H(N)-c*N^(3/4+eta)-N*(1+abs(H(N)))*d(z) >= 0.

The sentinel gives the old margin directly. For any actual zero,
N*d(z) <= (H(N)-c*N^(3/4+eta))/(1+abs(H(N))) < 1.
For arbitrarily large even N this forces d(z)=0. Thus RH holds for Uhat.
Conversely RH on Uhat makes d vanish and the old margin gives joint
positivity. Hence exactly

    UnifiedSpectralCertificate(U)
       <-> UNIVERSAL_RH_PLUS(Uhat) AND QuarterScaleMinorArcMargin
       <-> UNIVERSAL_RH_PLUS(U) AND PrimitiveDirichletGRH
                           AND QuarterScaleMinorArcMargin.

The strict inequality follows since H<=abs(H), the denominator is positive
and the subtracted power term is positive. No arithmetic upper-bound
asymptotic is needed.

## One Gram construction

On finitely supported vectors on the probe set, the diagonal form with
entries jointSlack_N(z) is positive semidefinite iff every entry is
nonnegative, iff a single real function B(N,z) satisfies

    B(N,z)^2 = jointSlack_N(z)

throughout the even tail. For the reverse implication take real square
roots. This is the Gram square of diagonal multiplication by B on
finite-support vectors; no boundedness or trace-class claim is necessary.

GOLDBACH_UNIFIED_GRAM_CONSTRUCTION is this single witness problem.
The construction is open and equivalent to the two substantive conditions,
not a new analytical estimate or a proof that they follow from each other.
When RH on Uhat is supplied the only remaining condition is the existing
quarter-scale minor-arc margin. A genuinely common HVR/AHVRPNT construction
of the factor is a possible further research goal, not established here.

## Capstone and evidence

The parameterized receiver consumes the certificate, constructs coverage,
recovers RH and the margin, and invokes the previous receiving theorem with
the two analytic adapters as arguments. The soft-A receiver reuses the
existing binaryFourierSplit and quarterScaleMajorArc_of_primitiveGRH.
No additional project axiom is declared. EventualStrongGoldbach remains
the target, not all-range Goldbach. The two temporary adapters remain
unproved as native theorems.

New modules are prepared source only. No Lean execution, native pass,
axiom readback, submission, polling, monitoring, explicit hashing, or
provider-pin/goal change. The previous conditional closure is scoped to
its exact revision. Proposed separate E: work target requiring assignment:
+GoldbachConjecture.UnifiedSpectralGoldbachAudit:leanArts.
