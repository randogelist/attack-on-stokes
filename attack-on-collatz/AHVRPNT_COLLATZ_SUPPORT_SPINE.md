# AHVRPNT–Mazur Collatz support spine

Status: B-Tier conditional Lean assembly. The source introduces no new axiom,
`sorry`, or `admit`. Native compilation has not yet been established for the
current revision by matching request-bound diagnostics.

## Modules

- `AttackOnCollatz/AHVRSupportCore.lean`
- `AttackOnCollatz/AHVRSupportEndpoint.lean`
- `AttackOnCollatz/AHVRSupportRate.lean`
- `AttackOnCollatz/AHVRSupportDynamics.lean`
- `AttackOnCollatz/AHVRSupportAnalytic.lean`
- `AttackOnCollatz/AHVRSupportPairPurity.lean`
- `AttackOnCollatz/AHVRSupportPairEquivalence.lean`
- `AttackOnCollatz/AHVRSupportPairDefect.lean`
- `AttackOnCollatz/AHVRSupportMazur.lean`
- `AttackOnCollatz/AHVRSupportMazurPublished.lean`
- `AttackOnCollatz/AHVRSupportPairCover.lean`
- `AttackOnCollatz/AHVRSupportPairDecomposition.lean`
- `AttackOnCollatz/AHVRSupportPairNativeSchedule.lean`

## Scalar support closure

The core specializes the existing `TotalVariationBound` to the bounded
indicator of a non-one orbit minimum. It proves

```text
MazurBadDensityGap
+ CollatzRateAbsorption
+ TotalVariationBound
+ PrimeBadSupportCofinalZero
-> OrbitMinimumCollatz.
```

`AHVRSupportRate.lean` proves the decay of

```text
sqrt (log (log X) / log X)
```

and discharges `CollatzRateAbsorption` internally.

`AHVRSupportDynamics.lean` proves, for positive starts,

```text
orbitMinimum n = 1 <-> exists t, iterate t n = 1
```

and therefore identifies the orbit-minimum formulation with literal shortcut
reachability.

## Prime-pair purity and defect

The ordered-prime-pair purity is

```text
primeMinimumPairPurityAt X
```

and the literal mismatch probability is

```text
primeMinimumPairDefectAt X.
```

The finite identity

```text
primeMinimumPairPurityAt X + primeMinimumPairDefectAt X = 1
```

is proved for every `X >= 2`. Hence

```text
PrimeMinimumPairPurity <-> PrimeMinimumPairDefectZero
```

and the purity-majorant and literal pair-defect-majorant forms of the moving
masked `H²` input are equivalent without loss.

Under positive density of both the good basin and the hypothetical bad basin,
total variation transfers both masses to prime starts. Their coexistence gives
a fixed pair-purity deficit, so prime-pair mismatch tending to zero forces
Collatz.

## Finite exceptional-mass reduction

`AHVRSupportPairCover.lean` lifts the existing finite theorem
`disagreement_indicator_le` from one shifted pair to the full ordered-prime-pair
law.

For a pair `p,q`, the smaller start and positive gap are used. The explicit
cover consists of:

```text
p <= B
or a heavy residue modulo 2^(10*j)
or a bad balanced-coalescence residue modulo 2^t.
```

The module defines

```text
pairRowCoverIndicator
pairExceptionalIndicator
pairExceptionalMass
PairCoverScale
PairCoverSchedule
CollatzMovingPairExceptionalMassZero
```

and proves the finite bound

```text
primeMinimumPairDefectAt X
  <= pairExceptionalMass X B t j
```

whenever `PairCoverScale X B t j` holds.

Thus the hard two-point input is reduced to one concrete proposition:
there exists a moving integer schedule for which the finite scale inequality
holds eventually and the corresponding prime-pair exceptional mass tends to
zero. This provider yields `CollatzMaskedMovingPairDefectH2` using the already
constructed native balanced-coalescence estimate.

## One-point/two-point split

`AHVRSupportPairDecomposition.lean` proves the exact finite identity

```text
pairExceptionalMass X B t j
  = pairSmallMass X B
  + pairHeavyMass X j
  + pairCoalescenceMass X t.
```

The first two terms are reduced to existing one-prime estimates:

```text
pairSmallMass X B
  <= 2 * B / #(primes <= X)

pairHeavyMass X j
  <= 2 * (C * heavyFractionBound j + 1 / #(primes <= X))
```

for the native dyadic-residue constant `C` and the required modulus range.
The residual term

```text
pairCoalescenceMass X t
```

is the only component depending jointly on the prime pair through its gap and
a bad coalescence residue class.

The reduced provider

```text
CollatzMovingPairCoalescenceMassZero
```

contains the moving one-point decay conditions, the finite scale condition,
and convergence of this residual coalescence mass. The module proves

```text
CollatzMovingPairCoalescenceMassZero
  -> CollatzMovingPairExceptionalMassZero.
```

## Canonical native schedule

`AHVRSupportPairNativeSchedule.lean` applies the already proved
`native_dynamicsScaleAbsorption` with constants `C=K=1`. At every sufficiently
large cutoff it chooses a depth `u(X)` satisfying

```text
2^(100*u(X)) <= X
```

and whose complete finite dynamics budget is bounded by a constant times
`rate X`.

The canonical schedule is

```text
barrier X          = scaleBarrier X (u X)
coalescenceDepth X = u X
heavyDepth X       = 5 * u X.
```

The finite scale condition follows from `scale_condition`. The small-start
ratio, heavy fraction, and inverse prime count are nonnegative summands of the
same dynamics budget, so their convergence to zero follows from
`collatzRate_tendsto_zero`. Therefore the entire one-prime schedule package is
constructed natively rather than assumed.

The sole residual two-prime proposition is

```text
CollatzNativePairCoalescenceMassZero
```

which asserts

```text
pairCoalescenceMass X (nativePairCoverSchedule.coalescenceDepth X) -> 0.
```

It yields both

```text
CollatzMovingPairCoalescenceMassZero
CollatzMovingPairExceptionalMassZero.
```

The principal capstones are

```text
AHVRPNT_MAZUR_PUBLISHED_COLLATZ_NATIVE_COALESCENCE_CLOSURE
AHVRPNT_SHARP_MAZUR_PUBLISHED_COLLATZ_NATIVE_COALESCENCE_CLOSURE.
```

Thus no small-start, heavy-row, prime-count, or moving schedule limit remains as
an independent hypothesis.

## Literal AHVR predicates

The analytic receiving modules define explicit finite objects:

```text
badVonMangoldtWeight
ahvrSupportAbscissa
movingAllMangoldtMass
movingBadMangoldtMass
movingBadSupportShare
AHVRMovingBadSupportZero
poleAllMangoldtMass
poleBadMangoldtMass
badPoleSupportShare
AHVRBadPoleShareZero
CollatzMaskedMovingToeplitzH2
CollatzMaskedMovingPairDefectH2
```

No hard analytic predicate is inhabited globally.

## Published Mazur interface

`AHVRSupportMazurPublished.lean` is the primary literature-aligned interface.
It defines the ordinary, unaccelerated map and proves the elementary ordinary/
shortcut equivalence for reachability of one:

```text
PublishedOrdinaryReachesOne n
  <-> exists t, iterate t n = 1
  <-> orbitMinimum n = 1              (for n > 0).
```

It also proves that the published strict count-below normalization transfers
to the package's inclusive uniform integer means.

The exact provider is

```text
MazurPublishedOrdinaryDensity
```

with two fields only:

1. positive lower density of ordinary starts reaching target `1`;
2. positive lower density of ordinary nonconvergent starts if a counterexample
   exists.

These are the two published conclusions actually needed by the pair-defect
closure. They yield `MazurGoodDensityGap` and `MazurBadDensityGap` without
assuming positive density for every possible orbit-minimum target.

## Optional stronger minimum-basin route

`AHVRSupportMazur.lean` retains

```text
MazurMinimumBasinDensity
```

as an optional stronger provider assigning positive density to every positive
fixed point of `orbitMinimum`. It is **not** identified with the published
fixed-target theorem, because that theorem assumes the target is not divisible
by three. The published nonconvergence theorem avoids this target restriction
and is used by the primary interface above.

## Main conditional closure

The most reduced literature-aligned chain is

```text
MazurPublishedOrdinaryDensity
+ FixedWindowVarianceRate
+ CollatzNativePairCoalescenceMassZero
-> PublishedOrdinaryCollatz.
```

The principal-sharp form replaces `FixedWindowVarianceRate` by

```text
SharpPrincipal.PrincipalSharp
+ RHToContinuousDyadicVariance.
```

The remaining substantive inputs are therefore:

- the exact imported/ported Mazur published density roots;
- the fixed-window variance premise, or its established AHVRPNT provider;
- vanishing of the canonical gap-dependent prime-pair coalescence mass.

A native work pass would verify only the conditional Lean composition at its
exact source revision. It would not prove any of these providers or establish
an unconditional Collatz theorem.
