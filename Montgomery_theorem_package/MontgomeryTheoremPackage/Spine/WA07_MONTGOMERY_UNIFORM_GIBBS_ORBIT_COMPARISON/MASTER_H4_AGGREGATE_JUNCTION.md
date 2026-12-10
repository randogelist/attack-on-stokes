# WA07-H4 — Master affine-rate versus signed-aggregate junction

Status: B-Tier analytical comparison.
Purpose: prevent an invalid shortcut from current individual affine power rates
to the WA07 fixed-fourth transition leaf.

## 1. Individual correlation rate

Suppose a uniform four-pattern prefix theorem gives, for every relevant
distinct four-shift system,

[
E_{max}(D;X)ll X^	heta.
]

The current Master uniform-complexity route naturally lives at
(	hetage 3/4).

Li_98's exact partial-summation receiver gives for one local fourth-wavelet cell

[
|mathcal E_{X,h}|
ll
X^{-3}
sum_{D} E_{max}(D;X).
]

There are

[
L^4asymp (X/h)^4
]

ordered shift tuples.  Summing the individual rate absolutely therefore gives

[
|mathcal E_{X,h}|
ll
X^{-3}(X/h)^4X^	heta
=
rac{X^{1+	heta}}{h^4}.
]

## 2. Compare with WA07-H4

The flexible fixed-fourth target has scale

[
rac1{hlog^{4+eta}(2h)}
]

for some (eta>0).

Thus the individual-rate route requires

[
rac{X^{1+	heta}}{h^4}
lesssim
rac1{hlog^{4+eta}(2h)},
]

or

[
h^3gtrsim
X^{1+	heta}log^{4+eta}(2h).
]

Ignoring the harmless logarithm, this means

[
hgtrsim X^{(1+	heta)/3}.
]

At the current uniform-complexity threshold (	heta=3/4),

[
rac{1+	heta}{3}=rac7{12}> rac12.
]

But the optimized WA07 fourth-wavelet grid ends at approximately

[
h<X^{1/2},operatorname{polylog}X.
]

Therefore the entire active H4 grid lies below the point where absolute
summation of individual (X^{3/4})-type affine errors becomes useful.

## 3. Consequence

The current Master objects

```text
UniformComplexityPrefixRate 4 theta
AffinePrefixPowerRate
fixed-system AffineHardyLittlewoodConjecture
```

cannot be inserted into WA07-H4 by termwise/absolute summation.

The needed arithmetic object is genuinely an **aggregate connected-fourth
rate**, for example either

```text
PrimeConnectedFourthFlexibleLogSaving
```

or the equivalent signed centered Hardy--Littlewood aggregate after the exact
wavelet transport.

This does not say Master/Hardy--Littlewood is irrelevant.  It says the Master
extension needed by WA07 must preserve the signed four-shift aggregate before
estimating errors.

## 4. Correct Master extension target

A useful Master-side endpoint should have the schematic form

[
sum_{Dinmathcal D(X,h)}
w_{X,h}(D),
igl(C_D(X)-mathfrak S_0(D)Xigr)
ll
rac{X^4}{hlog^{4+eta}(2h)}
]

with the exact normalization inherited from the WA07 Abel/wavelet transport,
rather than a bound on each (D) separately.

Equivalently, expose the actual connected fourth cumulant of the centered
von-Mangoldt window as one Master coordinate.

That is the correct junction between the existing Master program and WA07-H4.

## 5. Evidence boundary

This comparison is algebraic/scaling analysis.  It proves no aggregate
cancellation theorem and no Montgomery result.
