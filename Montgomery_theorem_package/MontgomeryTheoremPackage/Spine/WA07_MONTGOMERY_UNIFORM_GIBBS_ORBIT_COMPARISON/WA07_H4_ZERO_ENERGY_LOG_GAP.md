# WA07-H4 — RH zero-energy logarithmic gap

Status: B-Tier analytical frontier.
Target: CriticalHighShellFourthConnectedLaw.
This document records a literature-calibrated reduction, not a proof.

## 1. Gafni--Tao fourth-moment input

Gafni--Tao (arXiv:2505.24017) define

  N*(sigma,T)
    = #{rho_1,rho_2,rho_3,rho_4 :
        beta_j >= sigma, |gamma_j| <= T,
        |gamma_1+gamma_2-gamma_3-gamma_4| <= 1}.

For sigma <= 1/2 they record

  N*(sigma,T) ~ T^3 log^4 T,

hence

  A*(sigma)=3/(1-sigma).

Their Lemma 2.4 bounds the fourth moment of the explicit-formula zero sum by

  X^((1-theta)(1-sigma_-)A*(sigma_-)
     +4theta+4sigma_+-4+o(1)).

Under RH, sigma_-=sigma_+=1/2 and A*(1/2)=6. Therefore

  exponent
    = 3(1-theta)+4theta-2
    = 1+theta.

Writing ell=X^theta gives

  X^(-1) integral |S(x)|^4 dx
    <= X^(1+theta+o(1))
    = X*ell*X^o(1).

So the current zero-additive-energy technology reaches the exact polynomial
scale of the WA07-H4 prime-side donor.

## 2. Explicit logarithmic bookkeeping

In their proof the zero cutoff is

  T ~ (X/ell) log^2 X.

At sigma=1/2,

  N*(1/2,T) ~ T^3 log^4 T.

Using the crude coefficient bound |c_rho| <= ell/X gives schematically

  fourth moment
    <= X*ell * log^10 X

before hiding logarithms in X^o(1).

The optimized WA07-H4 arithmetic donor is instead

  max(0,C4(X,ell))
    <= X*ell / log^(5+delta)(2X/ell)

for one fixed delta>0.

Thus the direct unsigned Gafni--Tao route is separated from the needed target
by roughly fifteen logarithmic powers in the worst bookkeeping.  No polynomial
power of X is missing.

## 3. Where the loss occurs

The proof of Gafni--Tao Lemma 2.4:

  1. expands the fourth power over zero quadruples;
  2. bounds the Fourier kernel absolutely;
  3. applies Schur's test;
  4. replaces the signed weighted quadruple sum by N*(sigma,T).

This is exactly the step that WA07-H4 cannot afford.

The WA07 connected-fourth target first removes the pair/Wick part and then
retains the signs of the residual Fourier kernel.

Hence the missing theorem is not a better estimate for N*(1/2,T).  The
asymptotic T^3 log^4 T is already the correct unsigned energy scale.

The missing theorem is:

  SIGNED CENTERED ZERO-PAIR ENERGY LOG SAVING.

## 4. Pair-sum normal form

For one shell define the weighted pair-sum measure

  nu_h
    = sum_(gamma_1,gamma_2)
        a_(gamma_1)a_(gamma_2)
        delta_(gamma_1+gamma_2).

The fourth block moment is the Gram energy of nu_h against the translated
Fourier kernel of the log-time cell.

The unsigned Gafni--Tao argument controls

  ||nu_h||_(local energy)

after discarding the center phase.

WA07-H4 needs instead the centered signed quantity

  <nu_h - nu_h^Wick,
    K_Y * (nu_h - nu_h^Wick)>

in the exact one-sided upper direction, with logarithmic saving.

The large block-center phase

  exp(i Y (gamma_1+gamma_2-gamma_3-gamma_4))

is therefore essential arithmetic information.  Removing it by absolute
values produces precisely the log-gap above.

## 5. Why Rudnick--Sarnak does not close this

Restricted n-level correlation theorems concern microscopic tests that decay
in every transverse relative-zero direction and have restricted Fourier
support.

The WA07 pair-sum statistic constrains only

  gamma_1+gamma_2-gamma_3-gamma_4,

leaving two transverse directions unrestricted.  Its natural unsigned size is
therefore T^3 log^4 T rather than the T log T scale of a local four-level
correlation.

Consequently restricted GUE/n-level correlation is not a substitute for the
needed pair-sum cancellation.

## 6. Why current short-interval Gowers results do not close this

Recent fixed-order Gowers uniformity gives strong mean-approximation results
in short intervals, including almost-all intervals down to X^(1/3+epsilon)
and all intervals in longer ranges.

Their discrepancy scale is nevertheless of order H/log^A X, while WA07-H4
is a fluctuation-scale fourth-cumulant statement.  Near H=X^(1/2), the former
is polynomially larger than sqrt(H log(X/H)), regardless of fixed A.

Thus Gowers results may contribute to a transport argument but do not by
themselves provide CriticalHighShellFourthConnectedLaw.

## 7. Exact active donor

The strongest current zero-side donor should be registered as

  WA07_H4_SIGNED_CENTERED_PAIR_SUM_LOG_SAVING:

  after removing the Wick/pair contribution from the canonical weighted
  pair-sum measure, the translated block Gram energy is

    <= C/[h log^5(2h)]

  uniformly on the active WA07 dyadic shell grid.

This is definitionally close to CriticalHighShellFourthConnectedLaw and is
strictly weaker than the old moving-order relation-cloud law.

## 8. Consequence chain

  WA07_H4_SIGNED_CENTERED_PAIR_SUM_LOG_SAVING
    -> CriticalHighShellFourthConnectedLaw
    -> CriticalHighShellFourthMomentLaw
    -> local Fourier reproduction
    -> summable shell suprema
    -> WA04
    -> WA01.

No additional ordinary Montgomery root is introduced.

## 9. Evidence boundary

Gafni--Tao supply the unsigned power-scale calibration, not the signed
logarithmic saving. Rudnick--Sarnak and current Gowers results do not close
the missing estimate in their stated forms.

No unconditional WA07-H4 proof is claimed.
