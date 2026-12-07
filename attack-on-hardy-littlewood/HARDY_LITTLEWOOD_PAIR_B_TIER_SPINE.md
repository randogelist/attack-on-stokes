# Hardy–Littlewood pair B-Tier spine

Branch: `main`  
Target: B-Tier/A-Tierable conditional closure  
Package: `attack-on-hardy-littlewood`  
Provider observation: `randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78`

This lateral number-theory spine does not change the frozen MMSM project goal,
adopt a provider pin, or promote research evidence.

## 1. AX/WX convention

```text
AX_<NAME>  accepted A-Tier axiom input
WX_<NAME>  unresolved work-required axiom or provider
```

A native pass or formal implication closure does not promote `WX_*` to `AX_*`.
Promotion requires explicit user acceptance.

Current classification:

```text
AX_RH
AX_AHVRPNT
WX_PAIR_LOGDERIV_GRAM
WX_TWO_POINT_INPUT
```

The five internal work components are:

```text
WX_SHIFT_BOX_UNIFORMITY
WX_DIAGONAL_IDENTIFICATION
WX_SINGULAR_SERIES_IDENTIFICATION
WX_MOVING_MELLIN_CONTROL
WX_SUBCRITICAL_ERROR
```

## 2. Frozen subtarget

For each fixed positive even integer `h`,

\[
C_h(x)=\sum_{n\le x-h}\Lambda(n)\Lambda(n+h).
\]

The weighted target is

\[
\boxed{C_h(x)=\mathfrak S(h)x+o(x)}.
\]

After removal of proper prime powers and partial summation, the prime-only form
is

\[
\boxed{
\#\{p\le x:p+h\text{ prime}\}
\sim \mathfrak S(h)\frac{x}{(\log x)^2}.
}
\]

The quantifier is fixed `h` first, then `x → ∞`. No growing-gap uniformity is
claimed.

## 3. Selected conditional spine

```text
A0  fixed even gap and singular series
 |
A1  Euler factors and Ramanujan expansion
 |
A2  positive Fourier sideband selectors
 |
A3  Mellin representation and contour bookkeeping
 |
AX_RH                                           ACCEPTED A-TIER AXIOM
 |
WX_SHIFT_BOX_UNIFORMITY                         OPEN
WX_DIAGONAL_IDENTIFICATION                      OPEN
WX_SINGULAR_SERIES_IDENTIFICATION               OPEN
WX_MOVING_MELLIN_CONTROL                        OPEN
WX_SUBCRITICAL_ERROR                            OPEN
 |                 \       |       /            |
 +------------------ WX_PAIR_LOGDERIV_GRAM ------+
                              |
B1  weighted fixed-gap von Mangoldt correlation
 |
B2  unsmoothing and proper-prime-power removal
 |
R0  weighted Hardy-Littlewood for all fixed even gaps
 |
R1  prime-pair Hardy-Littlewood for all fixed even gaps
 |
+---- E1 finite Toeplitz Gram equivalence
+---- E2 band-limited Gram equivalence
+---- E3 Chebyshev-energy curvature equivalence
+---- E4 renormalized Ramanujan Gram equivalence
```

The canonical direct conditional closure is

```text
AX_RH
+ WX_PAIR_LOGDERIV_GRAM
+ PairBridgeSpine
-> HARDY_LITTLEWOOD_PAIR_ALL_FIXED_EVEN.
```

Lean endpoint:

```text
AX_RH_WX_PAIR_LOGDERIV_GRAM_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
```

## 4. WX pair-Gram package

`WX_PAIR_LOGDERIV_GRAM` is the complete moving two-point package, not a single
pointwise limit. It must include:

1. uniformity in the required moving complex-shift box;
2. exact diagonal Dirichlet-series identification;
3. exact singular-series or Ramanujan off-diagonal identification;
4. domination and limit interchange for the moving selector/Mellin family;
5. an error subcritical after Mellin inversion.

A restricted uniform two-over-two zeta-ratios formula is one sufficient
provider. A smaller provider is acceptable only after all five obligations are
proved from it.

The component assembly endpoint is

```text
WX_PAIR_LOGDERIV_GRAM_OF_COMPONENTS
```

The compatibility name
`PAIR_LOGDERIV_GRAM_PACKAGE_OF_COMPONENTS` remains available.

## 5. AHVRPNT attachment

The AHVR-facing classification is

```text
AX_AHVRPNT
WX_TWO_POINT_INPUT
```

with the chain

```text
AX_AHVRPNT
  -> AX_RH

AX_AHVRPNT + WX_TWO_POINT_INPUT
  -> WX_PAIR_LOGDERIV_GRAM

AX_RH + WX_PAIR_LOGDERIV_GRAM
  -> HARDY_LITTLEWOOD_PAIR_ALL_FIXED_EVEN.
```

Fixed-test AHVRPNT reconstruction, finite dual inversion, or individual
recovery of `Lambda(n)` does not by itself provide `WX_TWO_POINT_INPUT`.

Canonical endpoints:

```text
AX_AHVRPNT_WX_TWO_POINT_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
AX_AHVRPNT_WX_COMPONENTS_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
```

## 6. Equivalence ribs

The abstract spine records:

\[
\mathrm{HLB}_{\mathrm{all\ fixed}}
\Longleftrightarrow
\mathrm{FINITE\_TOEPLITZ\_GRAM},
\]

\[
\mathrm{HLB}_{\mathrm{all\ fixed}}
\Longleftrightarrow
\mathrm{BANDLIMITED\_GRAM},
\]

\[
\mathrm{HLB}_{\mathrm{all\ fixed}}
\Longleftrightarrow
\mathrm{CHEBYSHEV\_CURVATURE},
\]

and

\[
\mathrm{HLB}_{\mathrm{all\ fixed}}
\Longleftrightarrow
\mathrm{RENORMALIZED\_RAMANUJAN\_GRAM}.
\]

The Chebyshev rib is based on the exact finite identity

\[
F_x(h+1)-2F_x(h)+F_x(h-1)
=
2\sum_{n+h\le x}\Lambda(n)\Lambda(n+h).
\]

These ribs are currently proposition-level interfaces. Their literal analytic
objects remain to be formalized.

## 7. Lean source map

```text
PairCore.lean
  PairStatements
  PairAxiomInputs
    AX_RH
    WX_PAIR_LOGDERIV_GRAM
  PairBridgeSpine
  AHVRPairInterface
    AX_AHVRPNT
    WX_TWO_POINT_INPUT

PairEndpoint.lean
  AX_RH_WX_PAIR_LOGDERIV_GRAM_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
  AX_AHVRPNT_WX_TWO_POINT_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED
  HARDY_LITTLEWOOD_PAIR_EQUIVALENCE_ATLAS

PairFrontier.lean
  PairLogDerivativeComponents
  WX_PAIR_LOGDERIV_GRAM_OF_COMPONENTS
  AHVRPairComponentInterface
  AX_AHVRPNT_WX_COMPONENTS_TO_HARDY_LITTLEWOOD_PAIR_ALL_FIXED

PairPrebuild.lean
  pairPrebuildAXWXInputs
  synthetic AX/WX closed model

PairWorkCheck.lean
  HARDY_LITTLEWOOD_PAIR_B_TIER_PREBUILD_READY
```

## 8. Admission register

| Name | Classification | State |
|---|---|---|
| `AX_RH` | accepted A-Tier axiom | accepted input, not proved here |
| `AX_AHVRPNT` | accepted A-Tier axiom | accepted input, not proved here |
| `WX_PAIR_LOGDERIV_GRAM` | work axiom | open |
| `WX_TWO_POINT_INPUT` | work axiom | open |
| five `WX_*` Gram components | work axioms | open |
| weighted receiver | theoremic bridge | abstract Lean receiver prepared |
| unsmoothing and prime-power removal | classical bridge | abstract Lean receiver prepared |
| four equivalence ribs | finite/classical bridges | abstract Lean receivers prepared |

## 9. Native evidence boundary

The pre-convention proposition-level spine has a scoped Leaner-02 work pass at
its exact historical commit and request. That evidence is not rewritten by the
AX/WX rename.

The refactored source requires a fresh native work check. An exit-zero result
would verify only the logical assembly and synthetic closed model. It would not
prove `AX_RH`, discharge any `WX_*` obligation, prove Hardy–Littlewood, perform
final certification, admit a theorem to a database, or publish a verified
binary.

Exact work-check target:

```text
+AttackOnHardyLittlewood.PairWorkCheck:leanArts
```
