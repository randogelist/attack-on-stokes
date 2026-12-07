# attack-on-hardy-littlewood

B-Tier/A-Tierable attack on Hardy–Littlewood prime-pair asymptotics.
This package now has two separate tracks: the fixed-difference Conjecture B
spine and the earlier affine-form companion scaffold.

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

Its one distinguished research frontier is the complete moving two-point
logarithmic-derivative Gram package. Fixed-test or one-point AHVRPNT
reconstruction is explicitly not treated as sufficient for that estimate.

## Lean package

```text
package: attack-on-hardy-littlewood
default target: AttackOnHardyLittlewood
entry point: AttackOnHardyLittlewood.lean
```

Fixed-gap public endpoints:

```text
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_ALL_FIXED_FROM_LOGDERIV
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_IFF_FINITE_TOEPLITZ_GRAM
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_IFF_BANDLIMITED_GRAM
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_IFF_CHEBYSHEV_CURVATURE
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_IFF_RENORMALIZED_RAMANUJAN_GRAM
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_EQUIVALENCE_ATLAS
AttackOnHardyLittlewood.AHVRPNT_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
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

`AHVRPairInterface` additionally requires a named `twoPointInput`; it does not
assert that AHVRPNT alone supplies the quadratic Gram law.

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

The logical receiver source and the B-Tier spine are prepared on `main`.
Literal definitions of `Lambda`, `zeta`, singular-series matrices, Chebyshev
energy, Mellin selectors, and the analytic estimates have not yet been added to
this standalone package.

No local Lean, Lake, or kernel execution was used. No native WSL-Leaner request
was submitted in this batch because no exact worker was assigned. There is no
native work pass, final certification, database admission, unconditional
Hardy–Littlewood proof, or published binary evidence.
