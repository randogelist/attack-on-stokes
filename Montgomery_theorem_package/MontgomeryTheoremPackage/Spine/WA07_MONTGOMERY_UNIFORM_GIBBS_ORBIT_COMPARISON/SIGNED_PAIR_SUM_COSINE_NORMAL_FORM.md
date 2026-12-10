# WA07-H4 signed pair-sum cosine normal form

Status: B-Tier analytical reduction.
Active donor target: CriticalHighShellCenteredPairSumLaw.

## 1. Local cell kernel

Let the local log-time cell be

  I_B=[B-2,B+2].

For a real frequency omega,

  K_B(omega)
    = (1/4) integral_(B-2)^(B+2) exp(i omega t) dt.

After t=B+u,

  K_B(omega)
    = exp(i B omega)
      * (1/4) integral_(-2)^2 exp(i omega u) du
    = exp(i B omega) * sinc(2 omega),

with sinc(0)=1.

Hence

  Re K_B(omega)
    = cos(B omega) * sinc(2 omega).

The sinc factor is deterministic and localized.  The arithmetic cancellation
is entirely in the center phase cos(B omega).

## 2. Pair-sum coordinates

For the bandlimited fourth-wavelet packet write

  a_gamma = signed reciprocal-wavelet coefficient,

and for an ordered pair P=(gamma_1,gamma_2),

  b_P       = a_(gamma_1) a_(gamma_2),
  Lambda_P  = gamma_1+gamma_2.

Then the complex fourth Gram energy is exactly

  G_4(B,h)
    = sum_(P,Q)
        b_P b_Q
        cos(B(Lambda_P-Lambda_Q))
        sinc(2(Lambda_P-Lambda_Q)).

The diagonal/permutation Wick contribution is explicit and theoremic.

## 3. Centered research term

After removing the Wick upper model, define

  C_4^zero(B,h)
    =
      sum_(P,Q)
        b_P b_Q
        cos(B Delta_(P,Q))
        sinc(2 Delta_(P,Q))
      - Wick(h),

where

  Delta_(P,Q)=Lambda_P-Lambda_Q.

The active zero-side research law is

  C_4^zero(B,h)
    <= C/[h log^5(2h)]

uniformly for

  h=2^j log B,
  h < exp(B/2) B^2.

Negative values are favorable.

## 4. Why unsigned zero additive energy loses the problem

Replacing

  cos(B Delta) sinc(2 Delta)

by its absolute value produces a local additive-energy count of pair sums.
At critical-line height h the unsigned relation cloud has the classical
T^3 log^4 T scale.

Gafni--Tao's fourth-moment argument performs exactly this type of absolute
majorization through N*(1/2,T).  It reaches the correct polynomial X*ell
scale but discards the center oscillation, leaving positive logarithmic loss.

Thus no refinement of unsigned pair-counting alone can be expected to produce
the required negative log power.

## 5. Arithmetic interpretation of B

In the Montgomery application

  B ~ log X.

Therefore

  exp(i B gamma)=X^(i gamma).

This is exactly the oscillatory factor appearing in Landau--Gonek and the
explicit formula.

Consequently the signed pair-sum term is not arbitrary spectral cancellation:
it is an arithmetic four-zero coefficient at the prime scale X.

Schematically,

  cos(B(gamma_1+gamma_2-gamma_3-gamma_4))

is the real part of

  X^(i gamma_1) X^(i gamma_2)
  X^(-i gamma_3) X^(-i gamma_4).

This identifies the correct arithmetic transport target.

## 6. Prime-side image

After the explicit-formula / smooth-wavelet transport, the same term becomes
the connected fourth cumulant of a centered short prime window.

The desired prime-side bound is

  max(0,C4(X,ell))
    << X*ell/log^(5+delta)(2X/ell)

for one fixed delta>0 in the registered moving length range.

Thus the exact research bridge is:

  SIGNED ZERO PAIR-SUM COSINE CANCELLATION
    <-explicit formula->
  SIGNED CONNECTED FOUR-PRIME CUMULANT.

The problem is not to count quadruples; it is to preserve the oscillatory
sign through this transport.

## 7. Minimal research statement

A minimal scalar donor can be stated without Gibbs pressure, relation
lattices, or moving moment order:

  WA07_H4_SIGNED_PAIR_SUM_COSINE_LOG_SAVING:

  for every sufficiently large B and every active dyadic h,

    sum_(P,Q)
      b_P b_Q cos(B Delta_(P,Q)) sinc(2 Delta_(P,Q))
      - Wick(h)

    <= C/[h log^5(2h)].

Everything else in WA07-H4 is deterministic receiver or normalization work.

## 8. Evidence boundary

This cosine-sum saving is open.  The identity above is a derivation of the
target normal form, not a proof of the bound.
