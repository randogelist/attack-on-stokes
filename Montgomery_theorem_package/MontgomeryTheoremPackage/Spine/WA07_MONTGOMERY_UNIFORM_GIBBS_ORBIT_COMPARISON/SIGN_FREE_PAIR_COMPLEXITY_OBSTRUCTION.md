# WA07-H — obstruction to sign-free pair-complexity closure

Status: B-Tier analytical anti-route.
Fixed hypothesis for the support calculation: RH.

## 1. Purpose

The weighted/max-Schur pair-complexity donors were introduced as clean
sign-free sufficient conditions for the upper WA07 Dini law.

They are useful diagnostics, but they are too strong to be the actual route.

On the highest active fourth-wavelet shells, deterministic pair-sum crowding
forces the absolute pair complexity to be much larger than the required
log-saving threshold.

## 2. A coefficient-lower subband

Let h be one canonical fourth-wavelet scale and restrict to

  h <= gamma <= 3h/2.

For v=gamma/h in [1,3/2],

  upperBandlimitedMultiplier(v)=0,

while

  upperBandlimitedMultiplier(v/2)
    = cubicBSplineProfile(v)
    = (1/4)(2-v)^3
    >= 1/32.

Hence the base wavelet coefficient satisfies

  |b_h(gamma)|
    = 2 upperBandlimitedWaveletMultiplier(v/2)/gamma
    >= c/h

with an absolute c>0 (for example c=1/24).

Analytic multiplicity is at least one, so every actual grouped coefficient
on this subband has the same sign and

  |a_gamma| >= c/h.

Thus every ordered pair P from this subband has

  b_P=a_i a_j >0,
  b_P^2 >= c^4/h^4.

## 3. Number of distinct coordinates

Riemann--von Mangoldt gives total multiplicity in [h,3h/2] of size

  M_band ~ c0 h log h.

Montgomery's proved pair-correlation multiplicity-square theorem under RH gives

  sum_(gamma<=2h) m_gamma^2 << h log h.

Cauchy--Schwarz therefore gives

  #(distinct gamma in [h,3h/2])
    >= M_band^2 / sum_band m_gamma^2
    >> h log h.

Write n >> h log h for this distinct-coordinate count.

## 4. Pair-sum microcells at the actual center phase

The ordered pair sums from the subband lie in

  [2h,3h],

an interval of length h.

The exact local fourth-cell kernel is

  Re K_Y(Delta)
    = cos(B Delta) sinc(2 Delta),

with B=upperBlockY(Y).

Partition [2h,3h] into intervals of width

  delta = c1/B

with c1>0 fixed sufficiently small.

For two pair sums in the same cell,

  |Delta| <= c1/B,

so for all large B

  |cos(B Delta) sinc(2 Delta)| >= c2

for an absolute c2>0.

The number of cells is

  R << h B.

Let r_q be the number of ordered pairs in cell q. Since

  sum_q r_q = n^2,

Cauchy gives

  sum_q r_q^2
    >= n^4/R
    >> h^3 log^4 h / B.

## 5. Combined exact + nonzero absolute complexity

For a fixed pair P, another Q in the same microcell contributes in exactly
one of two ways:

  * if Lambda_P=Lambda_Q, it is charged by the exact-collision fibre;
  * if Lambda_P!=Lambda_Q, its absolute kernel is at least c2 and is charged
    by the weighted Schur term.

Therefore the combined coefficient-weighted sign-free complexity satisfies

  WeightedPairComplexity(Y,h)
    >> h^(-4) sum_q r_q^2
    >> log^4 h/(h B).

## 6. Normalize by the actual pair coefficient square mass

Under RH pair-correlation support,

  V_h << log h/h,

so

  pairWeightSquareTotal = V_h^2
    << log^2 h/h^2.

Hence any normalized factor K_w satisfying

  WeightedPairComplexity <= K_w V_h^2

must obey

  K_w(Y,h)
    >> h log^2 h/B.

## 7. Top active shell

The local fourth-wavelet terminal height is

  H_term(Y)=exp(B/2) B^2.

Because the grid is dyadic, the last active shell has

  h comparable to H_term(Y),

up to an absolute factor.

Consequently

  log h = B/2 + O(log B),

so

  B comparable to log h.

Therefore on the top active shell

  K_w(Y,h) >> h log h.

## 8. Contradiction with the sign-free donor

The RH-optimized sign-free sufficient donor asks, for some eta>0,

  K_w(Y,h) << h/log^(6+eta) h.

But the deterministic crowding lower bound gives

  K_w(Y,h) >> h log h.

The ratio is at least a positive power

  log^(7+eta) h.

Thus the clean sign-free weighted donor is incompatible with the high-shell
crowding scale.

The stronger maximum-row/max-fibre sign-free donors are ruled out a fortiori
as plausible global routes.

## 9. What this means for WA07

This is a positive structural result: it shows that the unresolved upper
problem is intrinsically SIGNED.

One must exploit cancellation in

  cos(B Delta)

and/or cancellation between the exact collision/Wick layer and the nonzero
mixing cloud.

Absolute additive-energy, Schur-row, or pair-crowding estimates cannot reach
the semantic Dini threshold.

This precisely explains why Gafni--Tao's Lemma 2.4, which takes absolute
values and uses Schur plus N*(T), reaches the correct polynomial scale but
cannot supply the required logarithmic WA07 gain.

## 10. Preferred upper research target after this obstruction

Retain

  CriticalHighShellCanonicalDiniRatioLaw

or equivalently

  CriticalHighShellExactPairDiniLaw,

as the semantic research leaf.

Structured SIGNED routes such as

  MASTER_SIGNED_CONNECTED_FOURTH_AGGREGATE

are now preferable to all sign-free pair-complexity donors.

The sign-free modules remain useful as diagnostic upper bounds and for
demonstrating the necessity of oscillatory cancellation.

## 11. Formalization tasks

SF01  Prove the explicit coefficient lower bound on v in [1,3/2].

SF02  Port an RH band multiplicity lower count from Riemann--von Mangoldt.

SF03  Use RHPairCorrelationMultiplicitySquarePort and Cauchy to obtain
      distinct-coordinate count >> h log h on the subband.

SF04  Formalize pair-sum microcell pigeonholing at width c/B.

SF05  Prove the elementary lower kernel bound for |Delta|<=c/B.

SF06  Combine exact-collision and Schur branches into the weighted lower
      complexity bound.

SF07  Compare the last active dyadic shell with exp(B/2)B^2.

These are theoremic/support tasks under RH. No new number-theory conjecture
is used in the obstruction.

## 12. Evidence boundary

The derivation uses standard RH zero-count and Montgomery pair-correlation
support, but the complete Lean obstruction theorem has not yet been compiled
or formally assembled.

No Montgomery closure follows. The conclusion is an anti-route: absolute
pair-complexity methods cannot be the sharp WA07 upper mechanism.
