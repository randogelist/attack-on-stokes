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
WX_PAIR_BRIDGE_SPINE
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

The fully named proposition-level conditional closure is

```text
AX_RH
+ WX_PAIR_LOGDERIV_GRAM
+ WX_PAIR_BRIDGE_SPINE
-> HARDY_LITTLEWOOD_PAIR_ALL_FIXED_EVEN.
```

`WX_PAIR_BRIDGE_SPINE` records that the literal analytic and finite receiving
bridges are still abstract providers. They are no longer hidden as an unnamed
parameter of the canonical front door.

The stable public front door is:

```text
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE
```

Its lower-level compatibility receiver is:

```text
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE_OF_SPINE
```

The pair-Gram work package is decomposed into:

```text
WX_SHIFT_BOX_UNIFORMITY
WX_DIAGONAL_IDENTIFICATION
WX_SINGULAR_SERIES_IDENTIFICATION
WX_MOVING_MELLIN_CONTROL
WX_SUBCRITICAL_ERROR
```

with the component-level closure:

```text
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE_FROM_WX_COMPONENTS
```

The bridge work package is separately decomposed into:

```text
WX_LOGDERIV_TO_WEIGHTED
WX_WEIGHTED_PRIME_PAIR
WX_TOEPLITZ_EQUIVALENCE
WX_BANDLIMITED_EQUIVALENCE
WX_CHEBYSHEV_CURVATURE_EQUIVALENCE
WX_RAMANUJAN_GRAM_EQUIVALENCE
```

The strongest proposition-level front door therefore exposes one accepted
input and eleven work inputs:

```text
AttackOnHardyLittlewood.HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE_FULLY_DECOMPOSED
```

`WX_PAIR_BRIDGE_SPINE_OF_COMPONENTS` assembles the six bridge obligations into
the compatibility bridge structure. It proves no bridge mathematics itself.

The AHVR-facing route is

```text
AX_AHVRPNT
+ WX_TWO_POINT_INPUT
-> WX_PAIR_LOGDERIV_GRAM
-> HARDY_LITTLEWOOD_PAIR_ALL_FIXED_EVEN.
```

Other canonical Lean endpoints:

```text
AttackOnHardyLittlewood.AX_RH_WX_PAIR_LOGDERIV_GRAM_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
AttackOnHardyLittlewood.AX_AHVRPNT_WX_TWO_POINT_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
AttackOnHardyLittlewood.WX_PAIR_LOGDERIV_GRAM_OF_COMPONENTS
AttackOnHardyLittlewood.WX_PAIR_BRIDGE_SPINE_OF_COMPONENTS
AttackOnHardyLittlewood.AX_AHVRPNT_WX_COMPONENTS_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
```

### Explicit promotion boundary

`ConditionalClosure.lean` defines a separate promoted bundle:

```text
PairPromotedAxiomInputs
  AX_RH
  AX_PAIR_LOGDERIV_GRAM
  AX_PAIR_BRIDGE_SPINE
```

and the theorem:

```text
AX_RH_AX_PAIR_LOGDERIV_GRAM_AX_PAIR_BRIDGE_SPINE_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
```

Constructing that promoted bundle is an explicit acceptance event. There is no
automatic conversion from `PairConditionalClosureInputs`, so compilation cannot
promote either WX package to AX status.

Compatibility endpoint names remain available. The dependency and admission map
is recorded in:

- [`HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.md`](HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.md)
- [`HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.json`](HARDY_LITTLEWOOD_PAIR_B_TIER_SPINE.json)
- [`HARDY_LITTLEWOOD_PAIR_PREBUILD_SUBMISSION.json`](HARDY_LITTLEWOOD_PAIR_PREBUILD_SUBMISSION.json)
- [`HARDY_LITTLEWOOD_AX_WX_NATIVE_WORK.json`](HARDY_LITTLEWOOD_AX_WX_NATIVE_WORK.json)
- [`HARDY_LITTLEWOOD_CONDITIONAL_FORMAL_CLOSURE_NATIVE_PASS.json`](HARDY_LITTLEWOOD_CONDITIONAL_FORMAL_CLOSURE_NATIVE_PASS.json)
- [`HARDY_LITTLEWOOD_FULLY_DECOMPOSED_SUBMISSION.json`](HARDY_LITTLEWOOD_FULLY_DECOMPOSED_SUBMISSION.json)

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

The unresolved tensor input is named:

```text
WX_AFFINE_TENSOR_H2
```

Compatibility endpoints remain:

```text
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_AFFINE
AttackOnHardyLittlewood.AHVR_HARDY_LITTLEWOOD_TWO_FAMILY
```

## Evidence boundary

The fully named conditional-closure snapshot passed on Leaner-02 at source
commit `8ca5ee6ed47e63e41e91527114dbde2e4861996e`. The complete folder target
built 16 jobs with exit code 0. The stable closure front door, its component
variant, the explicit promoted-input receiver, and the pair capstone all
reported no Lean axioms.

Accordingly:

```text
conditional proposition-level formal closure: PASSED
literal Lambda/zeta/singular-series instantiation: OPEN
WX_PAIR_LOGDERIV_GRAM: OPEN
WX_PAIR_BRIDGE_SPINE: OPEN
unconditional Hardy-Littlewood theorem: NOT CLAIMED
```

The eleven-component source is published at
`f0702aedec436d54575531c8ba93b0db2e7f621e` and submitted to Leaner-02 as
`hardy-littlewood-bridge-components-20261207-e02-f0702aed-01`. No request-bound
scheduler observation was available in the first read, so its operational
state is `UNKNOWN`, not inferred as queued or running.

The AX/WX pair target, the earlier complete-folder target, and the warning-free
complete-folder target also retain scoped native work passes at their exact
recorded source commits. See
[`HARDY_LITTLEWOOD_AX_WX_NATIVE_WORK.json`](HARDY_LITTLEWOOD_AX_WX_NATIVE_WORK.json).

All prebuilds are synthetic proposition-level models. Literal definitions of
`Lambda`, zeta functions, singular-series Euler products, Mellin selectors,
Schatten operators, and the required analytic estimates remain future source
providers.

A native exit zero is only a scoped Lean work pass for its exact source commit,
package, target, request, and worker. It is not final certification, database
admission, binary publication, or an unconditional Hardy–Littlewood proof.
