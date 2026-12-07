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

## Concrete statistics

The core uses the package's actual infinite `orbitMinimum` and defines:

- `OrbitMinimumCollatz`;
- `badMinimumIndicator`;
- `integerBadMass` and `primeBadMass`;
- `PrimeBadSupportCofinalZero`;
- `MazurBadDensityGap`;
- `CollatzRateAbsorption`;
- `primeMinimumPurityAt` and `PrimeMinimumPurity`.

The theorem

```text
orbitMinimumCollatz_of_prime_bad_support
```

proves the exact scalar closure

```text
MazurBadDensityGap
+ CollatzRateAbsorption
+ TotalVariationBound
+ PrimeBadSupportCofinalZero
-> OrbitMinimumCollatz.
```

It specializes the existing total-variation theorem to the bounded indicator
of a non-one orbit minimum and contradicts Mazur's eventual positive
bad-integer density gap at a cofinal cutoff where bad-prime mass is small.

## Native scalar and dynamical reductions

`AHVRSupportRate.lean` proves

```text
collatzRate_tendsto_zero
native_collatzRateAbsorption
```

so the explicit rate

```text
sqrt (log (log X) / log X)
```

no longer remains an external provider.

`AHVRSupportDynamics.lean` proves positivity of every shortcut iterate from a
positive start and the exact equivalence

```text
orbitMinimum n = 1 <-> exists t, iterate t n = 1.
```

It consequently identifies `OrbitMinimumCollatz` with literal finite shortcut
reachability and proves, from `MazurBadDensityGap` and `TotalVariationBound`,

```text
OrbitMinimumCollatz <-> PrimeBadSupportCofinalZero.
```

The AHVRPNT-facing version obtains total variation from the existing
`FixedWindowVarianceRate` receiver.

## Literal AHVR predicates

`AHVRSupportAnalytic.lean` instantiates the abstract support bundle with:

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
```

The masked-H2 predicate supplies an eventually dominating defect majorant that
tends to zero. The module proves natively that this contract yields
`PrimeMinimumPurity`.

## Direct prime-pair purity route

`AHVRSupportPairPurity.lean` defines the actual good and bad prime masses and
the ordered-prime-pair mean. It proves:

```text
primeGoodMass + primeBadMass = 1
primeMinimumPairPurityAt <= primeGoodMass^2 + primeBadMass^2
```

It introduces the explicit positive good-basin input

```text
MazurGoodDensityGap
```

and derives

```text
MazurGoodDensityGap
+ MazurBadDensityGap
+ TotalVariationBound
+ PrimeMinimumPairPurity
-> OrbitMinimumCollatz.
```

`AHVRSupportPairEquivalence.lean` proves the converse and packages

```text
OrbitMinimumCollatz <-> PrimeMinimumPairPurity
```

under the two Mazur density gaps and total variation.

## Exact pair-defect route

`AHVRSupportPairDefect.lean` defines

```text
differentMinimumIndicator
primeMinimumPairDefectAt
PrimeMinimumPairDefectZero
CollatzMaskedMovingPairDefectH2
```

and proves at every cutoff `X >= 2` the exact finite identity

```text
primeMinimumPairPurityAt X + primeMinimumPairDefectAt X = 1.
```

Consequently

```text
PrimeMinimumPairPurity <-> PrimeMinimumPairDefectZero
CollatzMaskedMovingPairH2 <-> CollatzMaskedMovingPairDefectH2
```

with no loss in the majorant. The direct endpoint

```text
AHVRPNT_MAZUR_COLLATZ_PAIR_DEFECT_H2_CLOSURE
```

therefore consumes a majorant of the literal probability that two prime starts
have different orbit minima, rather than an abstract `1 - purity` expression.

## Single Mazur minimum-basin provider

`AHVRSupportMazur.lean` introduces the one adapted arithmetic interface

```text
MazurMinimumBasinDensity
```

which assigns positive lower integer density to every positive value fixed by
`orbitMinimum`. The module proves the idempotence identity

```text
orbitMinimum (orbitMinimum n) = orbitMinimum n
```

and derives both previously separate inputs:

```text
MazurMinimumBasinDensity -> MazurGoodDensityGap
MazurMinimumBasinDensity -> MazurBadDensityGap.
```

Thus the main pair-defect closure now has the single-Mazur form

```text
MazurMinimumBasinDensity
+ FixedWindowVarianceRate
+ CollatzMaskedMovingPairDefectH2
-> OrbitMinimumCollatz.
```

This provider is the precise place where the ordinary-map version of Mazur's
predecessor theorem must be adapted to the package's shortcut map and actual
orbit-minimum basins.

## AHVR receiving contracts

`AHVRSupportStatements` names the three outstanding analytic formulations:

1. moving bad-support zero;
2. bad pole-share zero;
3. masked moving Toeplitz `H²`.

`AHVRSupportBridge` requires explicit implications

```text
moving support -> cofinal bad-prime support zero
pole share -> moving support
masked moving H² -> prime-minimum purity
prime-minimum purity -> cofinal bad-prime support zero.
```

The literal H2-to-purity implication and the separate direct pair-purity and
pair-defect routes are now proved inside the spine. No hard analytic support
theorem is declared globally.

## Public conditional endpoints

```text
MAZUR_COLLATZ_SUPPORT_CLOSURE
AHVRPNT_MAZUR_COLLATZ_SUPPORT_CLOSURE
AHVRPNT_MAZUR_COLLATZ_POLE_CLOSURE
AHVRPNT_MAZUR_COLLATZ_H2_CLOSURE
AHVRPNT_COLLATZ_MASKED_H2_EQUIVALENCE
AHVRPNT_COLLATZ_BAD_POLE_SHARE_EQUIVALENCE

MAZUR_COLLATZ_SUPPORT_CLOSURE_NATIVE_RATE
AHVRPNT_MAZUR_COLLATZ_SUPPORT_CLOSURE_NATIVE_RATE
AHVRPNT_MAZUR_COLLATZ_POLE_CLOSURE_NATIVE_RATE
AHVRPNT_MAZUR_COLLATZ_H2_CLOSURE_NATIVE_RATE

orbitMinimumCollatz_iff_shortcutReachability
orbitMinimumCollatz_iff_primeBadSupportCofinalZero
AHVRPNT_ORBIT_MINIMUM_COLLATZ_IFF_PRIME_BAD_SUPPORT
AHVRPNT_SHORTCUT_REACHABILITY_IFF_PRIME_BAD_SUPPORT

AHVRPNT_MAZUR_COLLATZ_LITERAL_SUPPORT_CLOSURE
AHVRPNT_MAZUR_COLLATZ_LITERAL_POLE_CLOSURE
AHVRPNT_MAZUR_COLLATZ_LITERAL_H2_CLOSURE
AHVRPNT_MAZUR_COLLATZ_DIRECT_PAIR_H2_CLOSURE
AHVRPNT_ORBIT_MINIMUM_COLLATZ_IFF_PAIR_PURITY
AHVRPNT_ORBIT_MINIMUM_COLLATZ_IFF_PAIR_DEFECT_ZERO
AHVRPNT_MAZUR_COLLATZ_PAIR_DEFECT_H2_CLOSURE

AHVRPNT_MAZUR_MINIMUM_BASIN_COLLATZ_PAIR_DEFECT_H2_CLOSURE
AHVRPNT_MAZUR_MINIMUM_BASIN_COLLATZ_IFF_PAIR_DEFECT_ZERO
AHVRPNT_MAZUR_MINIMUM_BASIN_COLLATZ_IFF_PAIR_PURITY
```

The AHVRPNT-facing closures consume the existing
`FixedWindowVarianceRate` premise and invoke
`AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input`. Thus the previously assembled
fixed-window/total-variation branch is reused rather than duplicated.

## Remaining mathematical obligations

The spine does not prove:

- `MazurMinimumBasinDensity`, including its ordinary-to-shortcut adaptation;
- the moving AHVR bad-support theorem;
- the normalized bad pole-share theorem;
- the moving, dyadically masked two-point Toeplitz `H²` estimate;
- moving-support deweighting to the bad-prime support condition;
- the fixed-window variance premise itself.

These are deliberately visible provider boundaries. A work-pass compilation
would verify only the conditional Lean composition at its exact source commit;
it would not establish Collatz or any provider above.
