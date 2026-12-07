# AHVRPNT–Mazur Collatz support spine

Status: B-Tier conditional Lean assembly. The source introduces no new axiom,
`sorry`, or `admit`. Native compilation has not yet been observed for this
revision.

## Modules

- `AttackOnCollatz/AHVRSupportCore.lean`
- `AttackOnCollatz/AHVRSupportEndpoint.lean`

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
```

The AHVRPNT-facing closures consume the existing
`FixedWindowVarianceRate` premise and invoke
`AHVRPNT_COLLATZ_TOTAL_VARIATION_one_input`. Thus the previously assembled
fixed-window/total-variation branch is reused rather than duplicated.

## Remaining mathematical obligations

The spine does not prove:

- the ordinary-map to shortcut-map form of Mazur's theorem;
- `MazurBadDensityGap`;
- asymptotic absorption of the explicit project rate;
- the moving AHVR bad-support theorem;
- the normalized bad pole-share theorem;
- the moving, dyadically masked two-point Toeplitz `H²` estimate;
- purity-to-support conversion;
- the fixed-window variance premise itself.

These are deliberately visible provider boundaries. A work-pass compilation
would verify only the conditional Lean composition at its exact source commit;
it would not establish Collatz or any provider above.
