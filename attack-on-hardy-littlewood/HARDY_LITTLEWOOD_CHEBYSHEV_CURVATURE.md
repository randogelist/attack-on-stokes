# Hardy–Littlewood Chebyshev-curvature reduction

Branch: `main`  
Scope: `attack-on-hardy-littlewood`  
Status: finite kernel theorem prepared; native result pending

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

For the symmetric product weight `a_ma_n` and positive `h`, reindexing the two
orientations gives

\[
\sum_{|m-n|=h}a_ma_n
=2\sum_{n+h\le X}a_na_{n+h}.
\]

This is the exact finite identity underlying the Chebyshev-curvature
formulation of Hardy–Littlewood B.

## 2. Lean theoremic core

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

The capstone finite theorem has the additive form

```text
E_N(h+1) + E_N(h-1) = 2*E_N(h) + Shell_N(h).
```

It is formulated for natural-valued finite weights and contains no research
axiom. The natural formulation isolates the combinatorial kernel algebra from
the later coefficient-domain and analytic realization.

## 3. Remaining work classification

The former single field

```text
WX_CHEBYSHEV_CURVATURE_EQUIVALENCE
```

can now be refined into the following remaining obligations:

```text
THEOREM_TRIANGULAR_KERNEL_CURVATURE
THEOREM_FINITE_WEIGHTED_ENERGY_CURVATURE

WX_CHEBYSHEV_COEFFICIENT_DOMAIN_LIFT
WX_CONTINUOUS_CHEBYSHEV_ENERGY_REPRESENTATION
WX_DISTANCE_SHELL_REINDEXING
WX_CHEBYSHEV_ASYMPTOTIC_TRANSFER
```

The first two entries are theoremic source. The four `WX_*` entries remain work
obligations until the literal von Mangoldt, real-valued integral, cutoff, and
asymptotic definitions are installed.

## 4. Native request

```text
request:
  hardy-littlewood-chebyshev-curvature-20261207-e02-40f33d79-01

source:
  40f33d791e82aa61155d67e19403b884afe8cde3

package:
  attack-on-hardy-littlewood

target:
  +AttackOnHardyLittlewood.ChebyshevCurvature:leanArts

worker:
  leaner-e-02

scheduler commit:
  acadd6dc764b328eda9b67bc3523893a50ef6299
```

At publication time, no request-bound workflow run had yet been observed.
Prepared source is not a native pass, final certification, database admission,
or an unconditional Hardy–Littlewood theorem.
