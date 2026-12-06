# Zeta-seven local admission spine

Branch: main  
Target: B-Tier

This directory separates independent theorem edges from their connecting bridges.
All current Lean files are prepared source; native work evidence is recorded
separately in immutable request bindings.

## Edge loop

| ID | Module | Public endpoint |
|---|---|---|
| E01 | PolynomialLattice | rational_polynomial_floor; irrational_of_small_polynomials |
| E02 | QuadraticDecay | pow_mul_exp_neg_sq_lt_one; quadratic_decay_threshold |
| E03 | FactorBudget | contraction_of_log_bounds |
| E04 | SquareBudget | log_le_of_square_budget; half_margin_balance; half_margin_pos |

Each edge imports Mathlib only. Pairs are E01/E02 and E03/E04, assigned to
leaner-e-01 and leaner-e-02 respectively. Each pair is to be published in one
scheduler push using two distinct, immutable module requests.

## Bridge loop

A bridge source may be constructed only after every listed prerequisite module
and its exact endpoint have been published and read back. Native acceptance is
a separate gate: missing or unbound compiler evidence remains UNKNOWN.

| ID | Planned module | Prerequisite endpoints | Purpose |
|---|---|---|---|
| B01 | PolynomialBridge | E01 irrational_of_small_polynomials; E02 quadratic_decay_threshold | Cofinal positive polynomial contraction implies irrationality |
| B02 | SquareBudgetBridge | E03 contraction_of_log_bounds; E04 log_le_of_square_budget and half_margin_balance | Cofinal square budgets and eventual factor bounds imply contraction |
| B03 | ZetaSevenBridge | B01 irrational_of_cofinal_quadratic_decay; B02 cofinal_decay_of_square_budgets | Specialize the receiver to the actual real part of zeta(7) |
| B04 | DenominatorBridge | B01 finite polynomial exclusion; B02 contraction_at_square_budget | One finite square budget forces a lower bound on a possible rational denominator |

B01/B02 form the first independent bridge pair; B03/B04 form the second.
These bridge modules are not present in the initial edge publication.

The requested marker `!=!` records a constructed bridge only when accompanied
by its exact evidence label. A source-built marker does not report a native
PASS, database admission, final certification, or unconditional irrationality.

## Open mathematical input

No edge manufactures the cofinal budget
`L(k)^2 <= 2^(k^2)` for the actual determinant family. The factor estimates,
polynomial realization, and cofinal arithmetic supply remain explicit inputs
to the planned zeta-seven receiver. Finite certificates can still yield
pointwise denominator exclusions without asserting cofinality.

Lean is pinned to 4.33.0 and Mathlib to
db584cd6d46c92f209a44c0f1c829460d327499d. The existing default package target and
the project goal are unchanged. No assistant-local Lean/Lake/kernel execution,
explicit hashing, or CI state polling is part of this source preparation.
