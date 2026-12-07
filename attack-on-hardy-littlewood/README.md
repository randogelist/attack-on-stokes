# attack-on-hardy-littlewood

B-Tier/A-Tierable attack on Hardy–Littlewood prime-pair asymptotics. The
package contains three separated tracks:

1. the original affine-form composition scaffold;
2. the fixed-even-gap pair-Gram spine;
3. the strengthened primitive-affine-pair spine.

## AX/WX convention

See [`AX_WX_NAMING.md`](AX_WX_NAMING.md).

```text
AX_<NAME>  accepted A-Tier axiom input
WX_<NAME>  unresolved work-required axiom or provider
```

A native pass, B-Tier receiver, or synthetic prebuild never promotes `WX_*` to
`AX_*`. Promotion requires explicit user acceptance.

Current principal names are:

```text
AX_RH
AX_AHVRPNT
WX_PAIR_LOGDERIV_GRAM
WX_TWO_POINT_INPUT
WX_AFFINE_TENSOR_H2
```

## Lean package

```text
package: attack-on-hardy-littlewood
default target: AttackOnHardyLittlewood
entry point: AttackOnHardyLittlewood.lean
toolchain: leanprover/lean4:v4.33.0
```

The package is core-only and has no external Lake dependency.

## Fixed-gap track

For every fixed positive even integer `h`, the selected target is

```text
sum_{n <= X-h} Lambda(n) Lambda(n+h)
  = singularSeries(h) * X + o(X).
```

The canonical conditional closure is

```text
AX_RH
+ WX_PAIR_LOGDERIV_GRAM
-> HARDY_LITTLEWOOD_PAIR_ALL_FIXED_EVEN.
```

The work package is decomposed into:

```text
WX_SHIFT_BOX_UNIFORMITY
WX_DIAGONAL_IDENTIFICATION
WX_SINGULAR_SERIES_IDENTIFICATION
WX_MOVING_MELLIN_CONTROL
WX_SUBCRITICAL_ERROR
```

The AHVR-facing route is

```text
AX_AHVRPNT
+ WX_TWO_POINT_INPUT
-> WX_PAIR_LOGDERIV_GRAM
-> HARDY_LITTLEWOOD_PAIR_ALL_FIXED_EVEN.
```

Canonical Lean endpoints:

```text
AttackOnHardyLittlewood.AX_RH_WX_PAIR_LOGDERIV_GRAM_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
AttackOnHardyLittlewood.AX_AHVRPNT_WX_TWO_POINT_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
AttackOnHardyLittlewood.WX_PAIR_LOGDERIV_GRAM_OF_COMPONENTS
AttackOnHardyLittlewood.AX_AHVRPNT_WX_COMPONENTS_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
```

Compatibility endpoint names remain available. The dependency and admission map
is recorded in:

- [`HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.md`](HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.md)
- [`HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.json`](HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.json)
- [`HARDY_LITTLEWOOD_PAIR_PREBUILD_SUBMISSION.json`](HARDY_LITTLEWOOD_PAIR_PREBUILD_SUBMISSION.json)

Exact work-check target:

```text
+AttackOnHardyLittlewood.PairWorkCheck:leanArts
```

## Strengthened primitive-affine-pair track

`PrimitiveAffinePair` records two positive-slope separated affine forms.
Primitivity and admissibility remain explicit propositions in the receiving
contract rather than being inferred from coefficient data.

Its accepted and unresolved inputs are:

```text
AX_AHVRPNT
WX_TWO_POINT_INPUT(pair)
```

The two genuinely second-order outputs remain graph-tensor realization and
summable Schatten decay. The source does not infer either from one-point
AHVRPNT alone.

Public strengthened endpoints:

```text
AttackOnHardyLittlewood.AX_AHVRPNT_WX_TWO_POINT_TO_HARDY_LITTLEWOOD_PRIMITIVE_AFFINE_PAIR
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_ALL_REGISTERED_PAIRS
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_FINITE_FAMILY
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_TWO_FAMILY_RATIO
```

Exact work-check target:

```text
+AttackOnHardyLittlewood.StrengthenedWorkCheck:leanArts
```

## Earlier affine scaffold

The unresolved tensor input is now named:

```text
WX_AFFINE_TENSOR_H2
```

Compatibility endpoints remain:

```text
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_AFFINE
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_TWO_FAMILY
```

## Evidence boundary

The earlier fixed-gap prebuild passed natively at its exact recorded source
commit. That receipt remains historical and is not rewritten by this naming
refactor. The refactored source requires its own fresh request-bound work check.

All prebuilds are synthetic proposition-level models. Literal definitions of
`Lambda`, zeta functions, singular-series Euler products, Mellin selectors,
Schatten operators, and the required analytic estimates remain future source
providers.

A native exit zero is only a scoped Lean work pass for its exact source commit,
package, target, request, and worker. It is not final certification, database
admission, binary publication, or an unconditional Hardy–Littlewood proof.
