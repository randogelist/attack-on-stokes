# attack-on-hardy-littlewood

B-Tier/A-Tierable attack on Hardy–Littlewood prime-pair asymptotics.
The package now contains three explicitly separated tracks:

1. the original affine-form composition scaffold;
2. the fixed-even-gap pair-Gram spine;
3. the strengthened primitive-affine-pair spine.

## Lean package

```text
package: attack-on-hardy-littlewood
default target: AttackOnHardyLittlewood
entry point: AttackOnHardyLittlewood.lean
toolchain: leanprover/lean4:v4.33.0
```

The package is core-only and has no external Lake dependency.

## Strengthened primitive-affine-pair spine

`PrimitiveAffinePair` records two positive-slope separated affine forms.
Primitivity and admissibility remain explicit propositions in the receiving
contract rather than being inferred from coefficient data.

The strengthened implication chain is:

```text
primitive + admissible
-> local factors
-> singular-series identification
-> finite local model
-> centered decomposition
-> rational-character bridge
-> fixed-denominator AHVR control

AHVRPNT + pair-specific two-point input
-> affine graph-tensor realization
-> summable Schatten decay
-> dyadic decay
-> high-denominator tail

finite local model + bounded-denominator control + denominator tail
-> residual mixing
-> smooth Hardy-Littlewood
-> sharp weighted Hardy-Littlewood
-> proper-prime-power removal
-> prime-pair Hardy-Littlewood
-> finite-family closure / two-family density ratio.
```

The two genuinely new second-order obligations remain separate:

```text
AttackOnHardyLittlewood.StrengthenedStatements.graphTensorRealization
AttackOnHardyLittlewood.StrengthenedStatements.summableSchattenDecay
```

They are supplied through `StrengthenedAHVRInterface`; the source does not
assert that one-point AHVRPNT alone proves them.

Public strengthened endpoints:

```text
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO
```

Exact native work-check target:

```text
+AttackOnHardyLittlewood.StrengthenedWorkCheck:leanArts
```

Capstone:

```text
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_STRENGTHENED_B_TIER_SPINE_READY
```

`StrengthenedPrebuild.lean` instantiates every abstract proposition by `True`.
It is a closed elaboration harness only. A successful build establishes that
the one-pair, recursive finite-family, and two-family proof paths elaborate; it
does not establish any prime-correlation or AHVR theorem.

## Fixed-gap track

For every fixed positive even integer `h`, the selected target is

```text
sum_{n <= X-h} Lambda(n) Lambda(n+h)
  = singularSeries(h) * X + o(X).
```

The fixed-gap dependency and admission map is recorded in:

- [`HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.md`](HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.md)
- [`HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.json`](HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.json)
- [`HARDY_LITTLEWOOD_PAIR_PREBUILD_SUBMISSION.json`](HARDY_LITTLEWOOD_PAIR_PREBUILD_SUBMISSION.json)

Its exact proposition-level work-check target is

```text
+AttackOnHardyLittlewood.PairWorkCheck:leanArts
```

with capstone

```text
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_B_TIER_PREBUILD_READY
```

The fixed-gap frontier remains the moving two-point logarithmic-derivative
Gram package, decomposed into shift-box uniformity, diagonal identification,
singular-series identification, moving Mellin control, and subcritical error.

## Earlier affine scaffold

The earlier endpoints remain available:

```text
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_AFFINE
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_TWO_FAMILY
```

They are retained as a minimal compatibility shell. The strengthened spine is
the preferred B-Tier frontdoor because it exposes every intermediate layer.

## Evidence boundary

All prebuilds are synthetic proposition-level models. Literal definitions of
`Lambda`, zeta functions, singular-series Euler products, Mellin selectors,
Schatten operators, and the required analytic estimates remain future source
providers.

A native worker exit zero for a named work-check is only a scoped Lean work
pass for its exact source commit, package, target, request, and worker. It is not
final certification, database admission, binary publication, or an
unconditional Hardy–Littlewood proof.
