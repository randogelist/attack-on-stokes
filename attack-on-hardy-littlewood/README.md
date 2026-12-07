# attack-on-hardy-littlewood

B-Tier/A-Tierable attack on Hardy–Littlewood prime-pair asymptotics.
This package has two separate tracks: the fixed-difference Conjecture B spine
and the earlier affine-form companion scaffold.

## Primary fixed-gap target

For every fixed positive even integer `h`,

```text
sum_{n <= X-h} Lambda(n) Lambda(n+h)
  = singularSeries(h) * X + o(X).
```

The prime-only consequence is

```text
#{p <= X : p+h is prime}
  ~ singularSeries(h) * X / log(X)^2.
```

The selected B-Tier dependency and admission map is recorded in:

- [`HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.md`](HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.md)
- [`HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.json`](HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.json)
- [`HARDY_LITTLEWOOD_PAIR_PREBUILD_SUBMISSION.json`](HARDY_LITTLEWOOD_PAIR_PREBUILD_SUBMISSION.json)

Its distinguished research frontier is the moving two-point
logarithmic-derivative Gram package. Fixed-test or one-point AHVRPNT
reconstruction is explicitly not treated as sufficient for that estimate.

## Lean package

```text
package: attack-on-hardy-littlewood
default target: AttackOnHardyLittlewood
entry point: AttackOnHardyLittlewood.lean
```

The exact proposition-level native work-check target is

```text
+AttackOnHardyLittlewood.PairWorkCheck:leanArts
```

with capstone

```text
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_B_TIER_PREBUILD_READY
```

Fixed-gap public endpoints:

```text
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_COMPONENTS
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_IFF_FINITE_TOEPLITZ_GRAM
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_IFF_BANDLIMITED_GRAM
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_IFF_CHEBYSHEV_CURVATURE
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_IFF_RENORMALIZED_RAMANUJAN_GRAM
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_EQUIVALENCE_ATLAS
AttackOnHardyLittlewood.AHVRPNT_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
AttackOnHardyLittlewood.AHVRPNT_HARDY_LITTLEWOOD_PAIR_FROM_COMPONENTS
```

The proposition-level source separates:

```text
RH
+ PAIR_LOGDERIV_GRAM_PACKAGE
-> weighted Hardy-Littlewood for all fixed even gaps
<-> prime-pair Hardy-Littlewood for all fixed even gaps
<-> finite Toeplitz Gram
<-> band-limited Gram
<-> Chebyshev-energy curvature
<-> renormalized Ramanujan Gram.
```

The Gram package is decomposed into five independently visible obligations:

```text
shiftBoxUniformity
diagonalIdentification
singularSeriesIdentification
movingMellinControl
subcriticalError
```

Zero control remains separate: the receiver consumes RH, or a future explicit
crossed-zero substitute, in addition to the five-component package.

`AHVRPairInterface` requires a named `twoPointInput`; it does not assert that
AHVRPNT alone supplies the quadratic Gram law. `AHVRPairComponentInterface`
refines that boundary by returning the five components separately.

## Closed prebuild model

`PairPrebuild.lean` instantiates every abstract proposition by `True` and every
bridge by a proof of the resulting tautology. This synthetic model is only a
compiler harness. It forces elaboration through the direct receiver, the
five-component receiver, all four equivalence ribs, and both AHVRPNT-facing
routes. It contains no claim about primes, zeta, RH, or the open Gram estimate.

`PairWorkCheck.lean` combines those paths into the single capstone above and
runs the package axiom reports through its import of `Audit.lean`.

## Affine companion track

For each fixed integer `k >= 1`, the earlier scaffold considers

```text
C_k(X) = sum_{n <= X} Lambda(n) Lambda(2*k*n + 1)
```

and the target `C_k(X) = S_k * X + o(X)` for the two affine forms `n` and
`2*k*n+1`.

Its public endpoints remain:

```text
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_AFFINE
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_TWO_FAMILY
```

They compose local-factor, Mellin, Tauberian, prime-power-removal, and affine
`H^2` provider interfaces. The unresolved affine tensor estimate remains
separate from the fixed-gap pair-Gram frontier.

## Status

The proposition-level B-Tier prebuild is ready for an exact native work-check
submission after the user assigns one `leaner-e` worker. The immutable request
must bind the then-current exact `main` commit to package
`attack-on-hardy-littlewood` and target
`+AttackOnHardyLittlewood.PairWorkCheck:leanArts`.

Literal definitions of `Lambda`, `zeta`, singular-series matrices, Chebyshev
energy, Mellin selectors, and the analytic estimates have not yet been added to
this standalone package. They are outside the scope of this proposition-level
prebuild check.

No local Lean, Lake, or kernel execution was used. No native WSL-Leaner request
has been submitted because no exact worker was assigned. There is no native
work pass, final certification, database admission, unconditional
Hardy–Littlewood proof, or published binary evidence.
