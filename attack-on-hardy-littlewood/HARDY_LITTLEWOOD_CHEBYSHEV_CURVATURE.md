# Hardy–Littlewood Chebyshev-curvature reduction

Branch: `main`  
Scope: `attack-on-hardy-littlewood`  
Status: finite kernel theorem passed natively; shifted-correlation extension submitted

## 1. Continuous target

For a finite coefficient family `a_n`, define the truncated step function

\[
\Psi_X(u)=\sum_{n\le X} a_n\mathbf 1_{[n,\infty)}(u)
\]

and its increment energy

\[
F_X(H)=\int_{\mathbb R}|\Psi_X(u+H)-\Psi_X(u)|^2\,du.
\]

Expanding the square and measuring interval intersections gives the finite
triangular-kernel representation

\[
F_X(H)=\sum_{m,n\le X}a_ma_n\,(H-|m-n|)_+.
\]

For integer `h>0`, the pointwise kernel satisfies

\[
(h+1-d)_+ +(h-1-d)_+
=2(h-d)_+ + \mathbf 1_{d=h}.
\]

Consequently,

\[
F_X(h+1)-2F_X(h)+F_X(h-1)
=\sum_{|m-n|=h}a_ma_n.
\]

For the symmetric product weight `a_ma_n` and positive `h`, finite Fubini and
orientation reindexing give

\[
\sum_{|m-n|=h}a_ma_n
=2\sum_{n+h<X}a_na_{n+h},
\]

with the exact inequality depending on the package cutoff convention.

## 2. Lean theoremic core

### Triangular-kernel curvature

`AttackOnHardyLittlewood/ChebyshevCurvature.lean` defines:

```text
natDistance
triangularKernel
distanceShellSelector
finiteNatSum
finiteDoubleSum
finiteChebyshevEnergy
finiteDistanceShell
```

and proves:

```text
triangularKernel_curvature
triangularKernel_curvature_weighted
finiteChebyshevEnergyTerm_curvature
finiteChebyshevEnergy_curvature
```

The finite capstone is

```text
E_N(h+1) + E_N(h-1) = 2*E_N(h) + Shell_N(h).
```

### Shell orientation and shifted correlation

`AttackOnHardyLittlewood/ChebyshevShell.lean` proves:

```text
natDistance_eq_iff_oriented_gap
finiteDistanceShell_eq_forward_add_backward
finiteDoubleSum_transpose
finiteDistanceShell_eq_two_forward_of_symmetric
finiteForwardGapShell_eq_shiftedCorrelation
finiteDistanceShell_eq_two_shiftedCorrelation_of_symmetric
finiteChebyshevEnergy_product_curvature_shiftedCorrelation
```

The last theorem has the exact finite form

```text
E_N(h+1) + E_N(h-1)
  = 2*E_N(h) + 2*ShiftedCorrelation_N(h)
```

for natural coefficient products and positive `h`.

## 3. Reduced work classification

The following items are now theoremic source rather than WX inputs:

```text
THEOREM_TRIANGULAR_KERNEL_CURVATURE
THEOREM_FINITE_WEIGHTED_ENERGY_CURVATURE
THEOREM_DISTANCE_SHELL_ORIENTATION
THEOREM_FINITE_FUBINI_TRANSPOSE
THEOREM_DISTANCE_SHELL_REINDEXING
THEOREM_FINITE_SHIFTED_CORRELATION_CURVATURE
```

The remaining Chebyshev work frontier is exactly:

```text
WX_CHEBYSHEV_COEFFICIENT_DOMAIN_LIFT
WX_CONTINUOUS_CHEBYSHEV_ENERGY_REPRESENTATION
WX_CHEBYSHEV_CUTOFF_ALIGNMENT
WX_CHEBYSHEV_ASYMPTOTIC_TRANSFER
```

These fields are collected in:

```text
ChebyshevCurvatureRemainingWork
```

and assembled by:

```text
WX_CHEBYSHEV_CURVATURE_EQUIVALENCE_OF_REMAINING_WORK
```

The reduced bridge and closure front doors are:

```text
PairBridgeReducedWorkInputs
WX_PAIR_BRIDGE_SPINE_OF_REDUCED_COMPONENTS
PairChebyshevReducedClosureInputs
HARDY_LITTLEWOOD_PAIR_CONDITIONAL_FORMAL_CLOSURE_CHEBYSHEV_REDUCED
```

The finite theorems are not fields of those work structures.

## 4. Native evidence

The triangular-kernel module passed on Leaner-02:

```text
request:
  hardy-littlewood-chebyshev-curvature-20261207-e02-40f33d79-01

source:
  40f33d791e82aa61155d67e19403b884afe8cde3

target:
  +AttackOnHardyLittlewood.ChebyshevCurvature:leanArts

run:
  47880225241

job:
  146842765953

result:
  FINISHED
  exit 0
  2 jobs built
```

Two nonfatal linter warnings from that snapshot were repaired at source commit
`fadffe38efbe7611daca59e2434855de658ad898`. The exact receipt is stored in
`HARDY_LITTLEWOOD_CHEBYSHEV_CURVATURE_NATIVE_PASS.json`.

The strongest shifted-correlation snapshot is bound to:

```text
request:
  hardy-littlewood-chebyshev-shifted-clean-20261207-e02-6311d1e7-01

source:
  6311d1e74c182769745a78563454e73dace4856d

target:
  +AttackOnHardyLittlewood.ChebyshevShell:leanArts

worker:
  leaner-e-02

scheduler commit:
  1b31a7dc1e0570b0a08510ee8e4760d19a7b9feb
```

The reduced conditional front door and integrated pair capstone have separate
immutable Leaner-02 requests. Until their exact terminal receipts are observed,
their native status is unknown.

## 5. Evidence boundary

The finite natural-valued combinatorial identities are theoremic. The literal
real-valued integral representation, von Mangoldt instantiation, cutoff
alignment, and asymptotic transfer remain open work providers.

No finite identity or native work pass proves the Hardy–Littlewood conjecture,
closes `WX_PAIR_LOGDERIV_GRAM`, constitutes final certification, admits a theorem
to a database, or publishes a certified binary.
