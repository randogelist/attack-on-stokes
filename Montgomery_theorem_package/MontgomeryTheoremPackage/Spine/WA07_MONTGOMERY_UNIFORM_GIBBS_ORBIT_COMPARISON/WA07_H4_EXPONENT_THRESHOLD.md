# WA07-H4 logarithmic exponent threshold

Status: B-Tier analytical optimization.
Parent: WA07-H4 fixed fourth-wavelet receiver.

## 1. Local reproduction

For a dyadic wavelet scale h, the fixed-fourth local reproduction estimate has
the form

[
sup_{J_Y}|D_h|
ll
left(hint_{I_Y}|D_h(t)|^4,dtight)^{1/4}
+O_N(h^{-N}).
]

Suppose

[
int_{I_Y}|D_h(t)|^4,dt
ll
rac1{h,(log(2h))^q}.
]

Then

[
sup_{J_Y}|D_h|
ll
(log(2h))^{-q/4}.
]

## 2. Dyadic shell summation

Write

[
h_j=2^jH,qquad H=log Y,
]

so

[
log h_j=log H+jlog2.
]

The shell sum is bounded by

[
sum_{jge0}
(log H+jlog2)^{-q/4}.
]

This has the integral-test behavior

[
asymp
egin{cases}
(log H)^{1-q/4}, & q>4,\
log J, & q=4	ext{ up to a finite cutoff }J,\
J^{1-q/4}, & q<4.
end{cases}
]

The WA07 terminal has (Jasymp Y). At the endpoint (q=4), the sum is
therefore of order

[
log Y=H,
]

whereas the Montgomery low-zero scale is only

[
(log H)^2.
]

Thus (q=4) is not sufficient for this receiver.

For every fixed

[
q=4+eta,qquad eta>0,
]

the infinite dyadic sum is already

[
O((log H)^{-eta/4})=o(1).
]

Hence every positive logarithmic reserve closes the deterministic shell
summation.

## 3. Minimal fixed-power law

The natural fixed-power research condition is therefore not the historical
log-five specialization but

[
existseta>0:qquad
M_4(Y,h)
ll
rac1{h,log^{4+eta}(2h)}
]

uniformly on the active fourth-wavelet grid.

In source this is

```text
CriticalHighShellFourthConnectedFlexibleLaw
```

or, at the narrower pair-sum level,

```text
CriticalHighShellCenteredPairSumFlexibleLaw.
```

The previous log-five statements are exactly the convenient case
(eta=1).

## 4. Prime-side donor

The compact Gevrey prime transport currently loses an additional exponent
(a>1). Consequently the conventional actual-prime donor remains naturally
at

[
max(0,C_4(X,ell))
ll
rac{Xell}{log^{5+delta}(2X/ell)}
]

for some (delta>0).

That donor is stronger than the minimal zero-side requirement, leaving
positive logarithmic room for the transport.

A future sharper bandlimited prime transport could potentially reduce the
prime-side exponent toward (4+eta), but this is not needed for the current
closure architecture.

## 5. Consequence

The optimized upper chain is

```text
PrimeConnectedFourthLogSaving                    [one sufficient donor]
  -> prime/zero connected-fourth transport
  -> CriticalHighShellCenteredPairSumFlexibleLaw
  -> CriticalHighShellFourthConnectedFlexibleLaw
  -> fixed-fourth local reproduction
  -> WA04
  -> WA01.
```

The active research leaf is therefore "some positive logarithmic reserve,"
not a prescribed exponent five.
