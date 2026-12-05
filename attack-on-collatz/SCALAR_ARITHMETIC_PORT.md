# Scalar arithmetic absorption — 2026-12-05

Status: B-Tier proof and uncompiled Lean source candidate. No new
compiler observation, axiom admission or theorem certification.

The exact pinned Mathlib source
[Chebyshev.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/NumberTheory/Chebyshev.lean)
already contains primeCounting_sub_theta_div_log_isBigO and
psi_sub_theta_le_mul_sqrt. Transfer to the literal local Finset
definitions supplies Delta_X=O(X/log X) and E_X=O(sqrt X).
No RH is used in those two auxiliary bounds.

For sufficiently large X, L=log X>=2, log L>=1 and
L^8<=sqrt X, using Real.isLittleO_log_rpow_rpow_atTop.
With H=1+ceil(L^4), L^4<=H<=2 L^4<X.
Also log(2X)<=2L. From the literal Selberg variance bound with
constant Cv and theta error with constant Ct:

  |1-theta/X| <= 4 Ct / L,
  2 Delta_X / X <= 2 Cd / L,
  E_X / X <= Ce / L,
  sqrt(V/(X H^2)) <= sqrt(20 Cv) / L,
  (2 H+1)(1+L)/X <= 10 / L.

Thus the arithmetic budget is at most
(4 Ct+2 Cd+Ce+sqrt(20 Cv)+10)/L. Since 1/L<=rate(X), this
supplies ArithmeticBudgetAbsorption. PrimeCountLower is not used
by this arithmetic proof but the existing predicate retains it
for compatibility with the earlier interface.

The new receiving theorem
AttackOnCollatz.AHVRPNT_COLLATZ_TOTAL_VARIATION_arithmetic_native
removes ArithmeticBudgetAbsorption from the premises, conditional
on successful native compilation of this source. It still takes
DynamicsScaleAbsorption, the quantitative 2026 coalescence estimate,
the prime residue/count providers, RH and the RH-to-Selberg/theta
adapters. The historical AHVRPNT-to-RH bridge remains open.
No unverified arithmetic assumption is promoted to a theorem.
