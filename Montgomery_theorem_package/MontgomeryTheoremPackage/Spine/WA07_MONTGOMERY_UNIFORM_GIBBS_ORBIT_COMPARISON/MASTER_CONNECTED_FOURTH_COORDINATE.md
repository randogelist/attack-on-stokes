# WA07-H4 — literal Master connected-fourth coordinate

Status: B-Tier exact-normal-form derivation.

## 1. Exact finite algebra

`ConnectedFourthAggregate_uncompiled.lean` defines for a finite base set and
a finite shift set the connected four-point kernel

  N * sum_n a(n,d1)a(n,d2)a(n,d3)a(n,d4)
  - pair12*pair34 - pair13*pair24 - pair14*pair23.

Summing this signed kernel over all four shifts gives exactly the
denominator-cleared fourth cumulant numerator of the row sum.

This identity is finite algebra. No Hardy--Littlewood, RH, or asymptotic input
is used.

## 2. Literal von-Mangoldt specialization

`PrimeConnectedAggregate_uncompiled.lean` specializes the identity to

  a(n,d) = Lambda(X+n+d+1)-1

with each shift centered in the base variable.

For X>0:

  discretePrimeConnectedFourthAggregate(X,l)
    = X^2 * discretePrimeFourthCumulant(X,l).

Hence the optimized normalized WA07 donor

  C4(X,l) <= X*l / log^(4+delta)(2X/l)

is exactly the denominator-cleared signed aggregate estimate

  Aggregate(X,l)
    <= X^3*l / log^(4+delta)(2X/l).

This is one moving arithmetic coordinate. It is not a family of tuplewise
absolute error bounds.

## 3. Distinct/repeated split

`DistinctConnectedFourthAggregate_uncompiled.lean` gives the exact partition

  Aggregate = DistinctAggregate + RepeatedAggregate.

The distinct part is the genuine four-distinct Hardy--Littlewood coordinate.
The repeated part is intended to be handled theoremically by RH second-moment
control, pointwise von-Mangoldt bounds, and the Newton/repeated-index machinery
already developed in Li_95.

Important boundary: the existing Li_95 repeated-index estimate was proved in
its FAR range. A full-range `RepeatedConnectedFourthNegligible` theorem still
has to be established before the distinct-only endpoint is promoted as
equivalent to the optimized H4 donor.

Therefore the active arithmetic research donor remains the FULL connected
aggregate until that bridge is proved.

## 4. Correct Master extension

The current Master affine sector supplies fixed-system normalized correlation
limits and several individual quantitative rate interfaces. Those do not
control this aggregate when four shifts move through a box of size l.

The correct new Master coordinate is:

  MASTER_SIGNED_CONNECTED_FOURTH_AGGREGATE

meaning the literal discrete aggregate above with its moving X,l normalization.

A useful endpoint should expose the aggregate as a single coordinate before
estimating it. It must not be reconstructed by summing absolute errors over
l^4 four-shift systems.

## 5. Relation to the zero-side H4 leaf

The intended chain is

  MASTER_SIGNED_CONNECTED_FOURTH_AGGREGATE
    -> discrete/continuous cumulant identification
    -> bandlimited prime-wavelet transport
    -> CriticalHighShellCenteredPairSumFlexibleLaw
    -> CriticalHighShellFourthConnectedFlexibleLaw
    -> local reproduction
    -> WA04
    -> WA01.

All arrows after the arithmetic aggregate estimate are theoremic/transport
obligations. The only arithmetic research statement in this chain is the
aggregate saving itself.

## 6. Literature boundary

Known RH second-moment estimates control the disconnected pair layer.
Montgomery--Soundararajan predict the Gaussian fourth moment, but the needed
uniform upper connected-cumulant estimate remains open.

Recent Gowers uniformity results have the correct interval-length reach but
their published discrepancy scale is too large to imply this fluctuation-scale
aggregate after four-shift summation. Gafni--Tao reaches the correct polynomial
fourth-moment scale under RH but loses the center phase by unsigned additive
energy / Schur majorization, leaving precisely the missing logarithmic
connected saving.

## 7. Evidence boundary

No proof of the aggregate saving is claimed. This document fixes the exact
arithmetic coordinate that a future Master extension should expose.
