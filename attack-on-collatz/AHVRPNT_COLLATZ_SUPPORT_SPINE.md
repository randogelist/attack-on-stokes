# AHVRPNT–Mazur Collatz support spine

Status: B-Tier conditional Lean assembly. The source introduces no new axiom,
`sorry`, or `admit`. Native compilation has not yet been established for the
current revision by matching request-bound diagnostics.

## Modules

- `AttackOnCollatz/AHVRSupportCore.lean`
- `AttackOnCollatz/AHVRSupportEndpoint.lean`
- `AttackOnCollatz/AHVRSupportRate.lean`
- `AttackOnCollatz/AHVRSupportDynamics.lean`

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

No inhabitant is declared globally.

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
```

The AHVRPNT-facing closures consume the existing
`FixedWindowVarianceRate` premise and invoke
`AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input`. Thus the previously assembled
fixed-window/total-variation branch is reused rather than duplicated.

## Remaining mathematical obligations

The spine does not prove:

- the ordinary-map to shortcut-map adaptation of Mazur's theorem;
- `MazurBadDensityGap` itself;
- the moving AHVR bad-support theorem;
- the normalized bad pole-share theorem;
- the moving, dyadically masked two-point Toeplitz `H²` estimate;
- purity-to-support conversion;
- the fixed-window variance premise itself.

These are deliberately visible provider boundaries. A work-pass compilation
would verify only the conditional Lean composition at its exact source commit;
it would not establish Collatz or any provider above.
