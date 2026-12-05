# Three-input Collatz frontier: mass-conserving arithmetic reduction

Status: B-Tier derivation and uncompiled source candidate.
No mathematical conclusion or global axiom has been admitted.

For X>=2 and H>=1 use the existing literal forward shift kernel K_H,
uniform integer mass U_X, and input b_X(m)=Lambda(m)/X on starts X.
Every column has sum one on starts(X+H), so

    sum_n (K_H b_X)(n) = psi(X)/X,
    sum_n U_X(n) = 1.

The triangle inequality then gives

    |1-psi(X)/X| <= mangoldtWindowDefect(X,H).

With E_X=psi(X)-theta(X)>=0 and Delta_X=pi(X) log X-theta(X),
the already derived prime-von-Mangoldt comparison implies

    windowDefect(X,H)
      <= 2 mangoldtWindowDefect(X,H)+2 Delta_X/X+2 E_X/X.

No independent Chebyshev error estimate is needed. The pinned Mathlib
Chebyshev estimates supply Delta_X=O(X/log X), E_X=O(sqrt X).
For the fixed H=windowLength(X)=1+ceil(log(X)^4), the boundary cost is
O(log(X)^5/X). Consequently the only required analytic arithmetic
input is the actual one-scale variance estimate

    sqrt(V(X,H)/(X H^2)) = O(rate(X)),
    V(X,H) = sum_(a=1)^X (psi(a+H)-psi(a)-H)^2,
    rate(X) = sqrt(log(log X)/log X).

The uniform ShortIntervalMeanSquare input implies this, in fact with
the stronger upper bound O(1/log X). FixedWindowVarianceRate asks only
for the selected H, and not for all H, nor for a particular convergence
of theta.

## Exact receiving endpoints

- AttackOnCollatz.AHVRPNT_COLLATZ_TOTAL_VARIATION_three_inputs:
  BalancedCoalescenceEstimate -> PrimeResidueUpper ->
  FixedWindowVarianceRate -> TotalVariationBound.
- AttackOnCollatz.AHVRPNT_COLLATZ_TOTAL_VARIATION_selberg_three_inputs:
  replaces FixedWindowVarianceRate by the original ShortIntervalMeanSquare.
- AttackOnCollatz.AHVRPNT_COLLATZ_TOTAL_VARIATION_frontier_reduced:
  actual RH, the coalescence and sieve hypotheses, and the explicit
  SelbergFromRH implication. The ChebyshevFromRH input is removed.

The 2026 frontier input is the quantitative balanced-coalescence statement
of Petojevic–Tamura, arXiv:2611.39424v1. The arXiv abstract confirms the
reported uniform bound and common-time equal-branch-count condition.
The complete exact specialization is still a literature premise,
not independently audited. Brun–Titchmarsh and the RH-to-Selberg
implication are separate classical arithmetic providers.

No claim of AHVRPNT-alone implying RH, absolute natural-density
almost-boundedness, or universal Collatz closure. All older endpoints
are retained. The E04 R4 submission is bound to the earlier exact
revision efa2350434351d732819a40fe19c88c776560861; no new native result
has been observed, and no new request is made by this source update.
