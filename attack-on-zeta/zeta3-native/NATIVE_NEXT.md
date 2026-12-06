# Next native replacements after the sharp reconstruction bridge

## Evidence boundary

The raw-input native route passed at source
`4a5f574490b6b152e05d5fe4ef937970b5fd3abd`, including all seven Beukers analytic
replacements. The complete sharp route then passed at source
`c5d486b73fce46949df708ea075482508e9b2119`. Neither soft-A route discharges the
historical AHVR resolvent premise.

The Hasse coefficient, fixed-slice continuity and direct finite-LCM parts below
are now implemented in a subsequent prepared candidate, with both complete
worker08 checks requested. They are documented in NATIVE_ARITHMETIC.md.
The generic coefficient contraction and literal analytic identities remain
future proof work. This plan adds no assumption or certification claim.

## Replacement order

| Priority | Exact retained boundary | Native replacement and required identification |
| --- | --- | --- |
| 1 | `Zeta3Beukers.shiftedLegendre_eq_int_poly` | Define the integer polynomial using `Polynomial.hasseDeriv n` of `X^n*(1-X)^n`; map it to the real Rodrigues polynomial, cancel the nonzero factorial, and reconstruct its coefficients in `range (n+1)`. |
| 2 | `eq1_integrableOn_aux1`, `eq1_integrableOn_aux2`, `eq3_integrableOn_aux` | Use polynomial continuity on each fixed-z compact square and `1-(1-x*y)*z >= 1-z > 0`; remove their incidental dependence on the binomial expansion. |
| 3 | `J_rr_linear`, `J_rs_linear`, then `linear_int` | Use literal interval membership and divisibility into the finite LCM, powers of divisibility, and a generic finite contraction of integer polynomial coefficients with the existing monomial identities. |
| 4 | `JJ_eq_form` and `double_integral_eq1/2/3` | Prove reusable Rodrigues integration-by-parts and rational-involution substitution lemmas, then identify their instantiations with the current literal integrands. |
| 5 | `JENN_eq_triple`, `J_ENN_rr`, `J_rr`, `J_rs` | Prove the actual integral-to-series bridge and share the monomial/base-mass calculation; retain exact indices, measures and normalization. |

### 1. Integer Hasse derivative first

For the integer polynomial

\[
Q_n=\operatorname{hasseDeriv}_n\bigl(X^n(1-X)^n\bigr),
\]

Mathlib at the pinned revision supplies `factorial_smul_hasseDeriv`,
`hasseDeriv_coeff`, `natDegree_hasseDeriv_le` and `iterate_derivative_map`.
The important bridge is equality of the image of `Q_n` with the original
real `shiftedLegendre n`, not merely a new polynomial definition. The degree
bound gives the exact existing integer-coefficient witness in `range (n+1)`.
This can remove `shiftedLegendre_eq_sum` and the explicit iterated-derivative
sum from the coefficient-integrality dependency chain.

The three fixed-slice compact integrability proofs still call that expansion
for continuity. Their separate replacements are needed before the actual
irrationality endpoint is independent of the expanded formula. Whole-cube
almost-everywhere integrability does not by itself prove a theorem for every
fixed slice, so the compact-square argument must remain explicit.

### 2. Denominator clearing as finite arithmetic

The denominator is the actual finite LCM over `Finset.Icc 1 n`. A positive
index in that interval divides the LCM; powers then clear the diagonal cubic
and off-diagonal quadratic denominators. For off-diagonal terms the proof
must show the relevant shifted indices are positive and at most the cutoff.
The real/integer cast and division identities remain explicit.

After this local divisibility replacement, a generic finite polynomial
contraction can assemble `linear_int` from the native integer coefficients
and the retained literal monomial endpoint `linear_int_aux`. This step does
not replace the analytic evaluation of those monomials.

### 3. Analytic transfer requires actual analytic bridges

The seven verified weighted-kernel replacements supply Fubini integrability,
positive moments and geometric decay. The equality between the original
double integral and the positive triple integral still requires:

- Rodrigues integration by parts with endpoint vanishing;
- the exact Legendre derivative identity;
- the rational substitution `g(t)=(1-t)/(1-(1-x*y)*t)` and its Jacobian;
- the existing monomial integral evaluations.

No inspected project-native endpoint already supplies those literal
identities. They are candidates for new reusable native proofs, not facts
that follow merely from AHVRPNT.

### 4. Share base mass with monomial evaluations

The current base weight is proved integrable using the exact mass
`2*zetaThree`, through `JENN_eq_triple 0 0` and `J_ENN_rr 0`. The diagonal
monomial evaluation also uses that analytic branch. Replacing the cube mass
alone would therefore not remove it from the full endpoint.

The existing project theorem `Zeta3MomentSeries.reciprocal_tail_hasSum` may
supply tail bookkeeping after an exact integral-to-series bridge; its inspected
source did not supply a verified replacement for that bridge. The rational
Euler-moment functional and one-variable zeta-seven seed integral have
different definitions and measures and cannot be substituted directly.

The generic native irrationality receiver accepts any finite constant C in
its geometric bound, so a separate proved integrable majorant could later
support a generalized concrete endpoint. Preserving the current public
`JJ_upper` statement still requires its exact `2*zetaThree` normalization.

## Submission and audit discipline

Each replacement preserves the existing public endpoint, proves its literal
identification, and receives an immutable worker08 request. Shared Beukers
changes require both complete raw and sharp endpoint checks; sharp-provider-only
repairs require the sharp target. The native audit permits the three standard
Lean axioms in the bridge proofs and exactly the selected input axiom in each
closed soft-A route. A failed candidate is retained with exact diagnostics.
No prepared replacement is recorded as passed before its native terminal event
and endpoint gates complete.

## What AHVRPNT contributes

The sharp input supplies native local L1 control of the literal corrected
prime sum. Shrinking-window averaging and a finite weighted-prefix argument
turn that into cofinal Mangoldt budgets, which the finite log-LCM identity
turns into denominator growth below the Beukers decay threshold. This removes
the need to derive or invoke ordinary PNT in the selected route. AHVRPNT does
not itself supply the special polynomial, integer coefficient witnesses,
Rodrigues/Mobius integral transfer or base-mass identity.
