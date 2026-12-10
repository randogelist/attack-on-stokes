# WA07-H — Banks pair-sum Poisson junction

Status: B-Tier analytical identification / contemporary literature junction.
Date checked: 2026-12-10.

## 1. Banks' pair-sum process

William D. Banks, *Pair correlation for sums of two ordinates of zeros of the
Riemann zeta function* (latest version July 15, 2026), assumes RH and studies
the multiset

  Z_2(T) = {(gamma_1,gamma_2): gamma_1,gamma_2>0,
                                gamma_1+gamma_2<=T},

with analytic multiplicity m_1 m_2.

His normalized pair-correlation function is

  G_2(alpha,T)
    = 3 (2pi/[T log T])^3
      sum_(P,Q in Z_2(T))
        exp(i alpha log T (Lambda_P-Lambda_Q))
        w(Lambda_P-Lambda_Q),

where

  Lambda_P=gamma_1+gamma_2,
  w(u)=4/(u^2+4).

This is exactly the degenerate four-zero linear form

  gamma_1+gamma_2-gamma_3-gamma_4.

Banks explicitly notes that this statistic is outside the standard
Rudnick--Sarnak n-level test class.

## 2. Proven and conjectural ranges

Banks proves

  G_2(alpha,T)
    = {T^(-2alpha) log T + (4/3) alpha^3 T^(-alpha)}
      {1+O(1/log log T)}

uniformly for

  0 <= alpha <= 2/3 - 2 log log T/log T.

He then predicts that pair sums behave like a Poisson process and explicitly
suggests

  G_2(alpha,T)=o(1)

uniformly for every fixed compact range

  1 <= alpha <= A,  A>1.

Extending the proof toward alpha=1 already requires a cancellation estimate
for one-sided sums over pairs of ordinates that is not supplied in the paper.

## 3. Exact WA07 parameter dictionary

For one WA07 shell, put

  h = upperShellHeight(Y,j),
  B = upperBlockY(Y).

The pair polynomial contains the phase

  exp(i B (Lambda_P-Lambda_Q)).

Taking Banks height T comparable to h (or 4h to contain all pair sums), the
corresponding Banks parameter is

  alpha_WA(Y,h) = B/log T.

In the optimized transition range

  X^(3/8-o(1)) < h < X^(1/2+o(1)),
  X=exp(B),

we have

  2-o(1) <= alpha_WA <= 8/3+o(1).

Thus the entire difficult WA07 transition lies inside Banks' CONJECTURAL
Poisson regime, but far outside his proved alpha<2/3 range.

## 4. Top active shell

The canonical fourth-wavelet terminal height is

  h_term = exp(B/2) B^2.

For the last active dyadic shell,

  log h = B/2 + O(log B),

and therefore

  alpha_WA = B/log(4h) = 2+o(1).

So the hardest top-shell statistic sits precisely near alpha=2.

## 5. Natural normalization of the WA07 weighted statistic

The canonical zero coefficient has scale roughly 1/h per zero, so four
coefficients convert Banks' natural unweighted normalization

  (T log T)^3

into the weighted scale

  log^3 h / h.

Define schematically the WA07/Banks normalized connected statistic

  G_WA(Y,h)
    := h * max(0,E_pair(Y,h))/log^3 h.

Then the clean flexible pair-sum donor

  max(0,E_pair)
    << 1/[h log^(4+eta)h]

is exactly

  G_WA(Y,h)
    << 1/log^(7+eta)h.

Thus the fixed-log WA07 request corresponds to roughly SEVEN logarithmic
powers of quantitative decay in the Banks normalization.

## 6. Why Banks' qualitative conjecture is not enough by itself

The exact WA07 upper receiver sums fourth-root shell costs over about B
dyadic logarithmic-frequency shells.

If one had only

  G_WA=o(1)

with no quantitative rate, then the cumulative Dini sum need not be
o((log H)^2).

A clean sufficient quantitative Banks-type input is

  G_WA(alpha,T)
    << log^(-7-eta) T

on the required moving shell range.

This is much weaker than polynomial decay in T, but stronger than a bare
o(1) statement.

## 7. Why this is a serious junction rather than renaming

Banks' process is independently defined and contemporary. It has:

  * the same pair-sum carrier;
  * the same four-zero degenerate linear form;
  * the same RH multiplicity convention;
  * a proved Montgomery-style formula in a disjoint low-alpha range;
  * a stated Poisson prediction in the high-alpha regime containing WA07.

WA07 adds two specializations:

  * reciprocal-zero/bandlimited wavelet weights in the individual ordinates;
  * the local sinc kernel and Dini summation over moving h.

A smooth weighted extension of Banks' method is therefore a natural upstream
research program for the signed WA07 upper leaf.

## 8. Proposed structured donor

Call the desired weighted extension

  BANKS_WA07_PAIR_SUM_POISSON_LOG_SAVING.

Schematic statement:

  for the canonical smooth ordinate profiles and pair kernel, uniformly over
  the WA07 transition pair-sum parameter alpha in [2-o(1),8/3+o(1)],

    G_WA(alpha,T)
      << log^(-7-eta) T

  for some eta>0.

Together with the existing smooth-profile/terminal transport, this supplies

  CriticalHighShellCenteredPairSumFlexibleLaw
    -> WA04
    -> WA01.

This donor is stronger than the exact Dini semantic leaf, but unlike the
sign-free Schur donor it is compatible with the expected Poisson pair-sum
statistics.

## 9. Sign-free obstruction versus Banks route

The sign-free pair-complexity route was shown to be impossible at the top
active shells because deterministic microcell crowding forces absolute pair
complexity of generic size.

Banks' G_2 keeps the oscillatory phase

  exp(i alpha log T Delta),

and is therefore precisely the kind of SIGNED cancellation that survives
that obstruction.

This is the central reason Banks' framework is a better upstream target than
absolute additive energy.

## 10. Relation to the prime connected-fourth route

Banks' proof itself is built from explicit-formula prime sums. The obstruction
to extending his range is cancellation in one-sided sums over zero pairs /
the corresponding prime-side terms.

Thus the two project descriptions

  BANKS pair-sum Poisson cancellation

and

  MASTER_SIGNED_CONNECTED_FOURTH_AGGREGATE

should be regarded as dual spectral/arithmetic descriptions of the same
signed WA07 frontier, not unrelated conjectures.

## 11. Evidence boundary

Banks' theorem is proved only in alpha<2/3. The WA07 range alpha~2..8/3 is
not covered by the theorem.

The log^(-7-eta) weighted extension is a project research target, not a
published theorem and not a consequence of Banks' qualitative prediction.

No Montgomery closure or evidence promotion is claimed.
