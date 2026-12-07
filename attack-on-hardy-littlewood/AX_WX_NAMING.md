# AX/WX axiom naming convention

Branch: `main`  
Scope: `attack-on-hardy-littlewood`

## Rule

```text
AX_<NAME>
```

is an accepted A-Tier axiom input. It may be used openly in an A-Tier
conditional theorem and must remain visible in theorem signatures and axiom
audits.

```text
WX_<NAME>
```

is a work-required axiom or provider. It marks an unresolved mathematical
obligation. A B-Tier receiver, synthetic prebuild, or native compilation may
exercise a `WX_*` input, but none of those events promotes it to `AX_*`.

Promotion is only:

```text
WX_<NAME> --explicit user acceptance--> AX_<NAME>
```

Renaming, compilation, cache reuse, an exit-zero work check, or formal closure
of an implication is not promotion.

## Current fixed-gap classification

```text
AX_RH
WX_PAIR_LOGDERIV_GRAM
  WX_SHIFT_BOX_UNIFORMITY
  WX_DIAGONAL_IDENTIFICATION
  WX_SINGULAR_SERIES_IDENTIFICATION
  WX_MOVING_MELLIN_CONTROL
  WX_SUBCRITICAL_ERROR
```

The direct conditional closure is therefore

```text
AX_RH
+ WX_PAIR_LOGDERIV_GRAM
-> HARDY_LITTLEWOOD_PAIR_ALL_FIXED_EVEN.
```

## Current AHVRPNT classification

```text
AX_AHVRPNT
WX_TWO_POINT_INPUT
```

The AHVR-facing closure is

```text
AX_AHVRPNT
+ WX_TWO_POINT_INPUT
-> WX_PAIR_LOGDERIV_GRAM
-> HARDY_LITTLEWOOD_PAIR_ALL_FIXED_EVEN.
```

The strengthened affine track uses the same names pairwise:

```text
AX_AHVRPNT
+ WX_TWO_POINT_INPUT(pair)
-> graph-tensor realization
-> summable Schatten decay
-> affine Hardy-Littlewood closure.
```

The earlier affine scaffold names its unresolved tensor estimate
`WX_AFFINE_TENSOR_H2`.

## Source policy

Mathematical propositions may keep descriptive names such as
`riemannHypothesis` or `uniformLogDerivativeGram`. Their admitted witnesses,
input bundles, and public conditional closures use `AX_*` and `WX_*` names.
Compatibility theorem names may remain, but the canonical frontdoor names must
show the AX/WX dependency.

Historical native receipts remain bound to their original source commits and
names. A naming refactor requires a fresh native work check; it does not rewrite
or upgrade earlier evidence.
