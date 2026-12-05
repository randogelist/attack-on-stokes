# Eventual strong Goldbach — conditional formal-closure candidate

Status: B-Tier derived receiving route; soft A-Tier Lean candidate, not native
verified. Exact source baseline: bc12692632497cdea76c383f2795065d114ee762. No root MMSM/GGH goal change.

## Target and inputs

EventualStrongGoldbach means existence of X such that every even N >= 4
with N >= X is a sum of two actual primes. It needs no finite-base overlap.

The existing project Universal RH predicate is reused literally from
LanglandsAssembly.UniversalGrandRHBridge. Its abstract family must have
DirichletCoverage (forward zero preservation for every primitive character,
including conductor one). The first receiving theorem proves literal
PoissonLelong.PrimitiveDirichletGRH from coverage and Universal RH; it does not
admit either a new RH proposition or an automatic coverage axiom.

The arithmetic definitions are concrete: Q=floor(N^(1/4)), arcs centered at
reduced a/q with radius Q/(qN) on the torus, the actual prime exponential sum,
the signed integrals, and the classical singular series product. All use the
same N, Q, prime weights, and complementary domains.

## Temporary A-Tierable adapters

Only two nonstandard axioms are declared in EventualGoldbachAxioms.lean:

* binaryFourierSplit : BinaryFourierSplit
  = actual weighted prime-pair count equals major plus minor integrals.
  Source: finite roots-of-unity/Fourier coefficient extraction and
  complementary-arc integration; see the prior Goldbach B-Tier manuscripts.
* quarterScaleMajorArc_of_primitiveGRH :
    PoissonLelong.PrimitiveDirichletGRH -> QuarterScaleMajorArcEstimate
  = for each epsilon>0 an eventual bound
    |majorContribution(N)-N*singularSeries(N)| <= C_epsilon*N^(3/4+epsilon).
  Source: [quarter-scale B-Tier derivation](UNIVERSAL_RH_GOLDBACH_RAMANUJAN_SCALE_B.md),
  originally published at 6992116af8296b1489b04658859d960e29f2f5f1.
  This imports the conditional mathematical result, not a native proof.

## Open input (not an axiom)

GOLDBACH_QUARTER_SCALE_MINOR_ARC_MARGIN:
there exist eta>0, c>0 and X such that every even N>=max(4,X) satisfies

    N*singularSeries(N) + minorContribution(N) >= c*N^(3/4+eta).

This retains arbitrary positive eta; there is no conservative exponent
selection, no fixed absolute margin, and no assertion that Universal RH alone
implies this condition.

## Receiving spine

1. primitiveGRH_of_universal
2. quarterScaleMajorArc_of_primitiveGRH (temporary axiom)
3. totalError_of_majorArc (uses BinaryFourierSplit)
4. quarterScaleMargin_of_error:
   choose epsilon=eta/2, use real-power divergence to dominate the error,
   and preserve the original eta with coefficient c/2 on a larger tail.
5. weightedMargin_of_majorArc_and_minorMargin
6. eventualGoldbach_of_weightedMargin (actual finite prime-pair positivity)
7. EVENTUAL_STRONG_GOLDBACH_OF_UNIVERSAL_RH

A fully parameterized variant
EVENTUAL_STRONG_GOLDBACH_OF_UNIVERSAL_RH_AND_INPUTS
takes the two analytic adapters as arguments rather than declaring them as
axioms. The soft-A candidate instantiates those two arguments with the
explicit temporary axioms. Neither variant asserts an inhabitant of the
minor-arc condition or the Universal RH hypothesis.

Stronger output: GOLDBACH_WEIGHTED_QUARTER_MARGIN_OF_UNIVERSAL_RH supplies an
eventual positive lower bound of order N^(3/4+eta) for the actual weighted count.

## Verification boundary

The Lean source is prepared only. No Lean/Lake/kernel audit has run.
EventualGoldbachAudit.lean contains the future theorem-level axiom checks.
Expected project axiom whitelist for the soft-A endpoint: the two named
temporary adapters only (in addition to standard Lean logical axioms).
This is an expectation to be checked, not observed audit output. Other
existing AHVRPNT/HXY/HVR/Cayley axioms are not required by this receiving spine.

Package: Goldbach_conjecture; proposed narrow work-check target:
+GoldbachConjecture.EventualGoldbachAudit:leanArts.
The sibling LanglandsAssembly path dependency and Mathlib foundation are
retained. A matching package lock and native build integration are not yet
verified. Native execution needs an explicit E: worker assignment and
authorization for this supporting target. No submission or certification.
