# WA07-H4 prime connected-fourth transport

Status: B-Tier analytical bridge target.
Source donor: `PrimeConnectedFourthDonor_uncompiled.lean`.
Zero-side target: `CriticalHighShellCenteredPairSumLaw`.

## 1. Actual prime donor

The source file defines, using Mathlib's `Chebyshev.psi`,

[
Delta_ell(x)=psi(x+ell)-psi(x)-ell.
]

For (x) averaged on ([X,2X]), write

[
mu=EDelta_ell,qquad
V=E(Delta_ell-mu)^2,
]

and

[
C_4(X,ell)
=
E(Delta_ell-mu)^4-3V^2.
]

The exact donor is

[
max(0,C_4(X,ell))
ll
rac{Xell}{log^{5+delta}(2X/ell)}
]

for one fixed (delta>0), uniformly in the moving range

[
X^{1/10}leellle C_0X/loglog X
]

for every fixed (C_0>0).

This is `PrimeConnectedFourthLogSaving`.

## 2. Target zero-side law

For the canonical bandlimited fourth wavelet at log-time center (B) and
frequency scale (h), the zero-side target is

[
C^{zero}_4(B,h)
le
rac{C}{hlog^5(2h)}.
]

In source this is represented by

[
	exttt{CriticalHighShellCenteredPairSumLaw}.
]

The exact spectral kernel is already theoremically reduced to

[
cos(BDelta),operatorname{sinc}(2Delta)
]

with the Wick contribution removed.

## 3. Scale dictionary

The local wavelet construction uses

[
X=e^B,qquad ellasymp X/h.
]

Hence

[
log(2X/ell)asymp log(2h).
]

The prime donor scale becomes

[
rac{Xell}{log^{5+delta}(2X/ell)}
asymp
rac{X^2/h}{log^{5+delta}(2h)}.
]

The wavelet normalization contributes the two factors (X^{-1/2}) coming
from the centered explicit-formula/prime-window readout, so the normalized
fourth connected term is

[
ll
rac{1}{hlog^{5+delta}(2h)},
]

which is stronger than the zero-side (1/[hlog^5(2h)]) target.

Thus there is logarithmic room for the finite Abel/Gevrey transport.

## 4. Exact transport tasks

The bridge should be formalized as the following sequence.

### PT01 — compact wavelet identity

For the actual fixed compact/bandlimited profile, express the normalized
prime wavelet as a finite Abel combination of the short-window errors
(Delta_ell), with total coefficient variation (O(1)).

### PT02 — centering compatibility

Show that centering the wavelet commutes with the finite Abel combination up
to the already-controlled mean term.

### PT03 — fourth cumulant multilinearity

Expand the fourth cumulant of the Abel combination. Keep the connected
four-point aggregate signed. Do not apply triangle inequality to each
four-shift error separately.

### PT04 — moving-range admission

Verify that every prefix length appearing in the transport lies in

[
X^{1/10}leellle C_0X/loglog X
]

except for the small-prefix tail, which is deterministically negligible.

### PT05 — logarithmic scale conversion

Use (ellasymp X/h) to convert the donor's
(log(2X/ell)^{-(5+delta)}) into
(log(2h)^{-5}) with a positive reserve.

### PT06 — explicit-formula identification

Under RH, identify the resulting prime wavelet connected fourth with the
canonical zero-wavelet pair-sum connected fourth, including archimedean and
prime-power remainders.

## 5. Anti-circularity

The transport bridge must not be encoded as a field

```text
supply : CriticalHighShellCenteredPairSumLaw
```

inside the prime donor.

The prime donor is an actual arithmetic cumulant estimate. PT01--PT06 are
separate theoremic/bridge obligations. A future Lean theorem should have the
shape

```text
AX02_RH
-> PrimeConnectedFourthLogSaving
-> CriticalHighShellCenteredPairSumLaw
```

after all explicit transport data are constructed.

## 6. Current assessment

This is now the strongest arithmetic route into the WA07 upper sector:

```text
PrimeConnectedFourthLogSaving
  -> PT01--PT06
  -> CriticalHighShellCenteredPairSumLaw
  -> CriticalHighShellFourthConnectedLaw
  -> fixed fourth wavelet law
  -> WA04
  -> WA01.
```

It requires fixed fourth order only. It supersedes the earlier logarithmically
growing (2k_h)-point donor as the preferred route.

The research burden is the prime connected-fourth logarithmic saving itself;
the remaining transport is substantial but structurally theoremic and
A-Tierable.

No proof of the donor or transport is claimed by this document.
