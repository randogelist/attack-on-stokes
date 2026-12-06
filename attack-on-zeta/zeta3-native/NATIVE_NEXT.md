# Next native replacements after the sharp reconstruction bridge

## Evidence boundary and completed cuts

Both complete native routes passed at source
`8165544d90638002991e22f137e5bada1bf8d7d9`. The raw arithmetic target also
completed the Hasse and transitive proof-dependency gates. The coefficient,
fixed-slice continuity and direct finite-LCM replacements below are now
verified native cuts; see [NATIVE_ARITHMETIC.md](NATIVE_ARITHMETIC.md).
Neither soft-A route discharges the historical AHVR premise or establishes
final certification.

| Completed boundary | Verified replacement |
| --- | --- |
| `shiftedLegendre_eq_int_poly` | Integer Hasse derivative, exact real Rodrigues identification, degree bound and finite integer-coefficient sum. |
| `eq1_integrableOn_aux1`, `eq1_integrableOn_aux2`, `eq3_integrableOn_aux` | Polynomial continuity and a strictly positive denominator on each fixed-z compact square. |
| `J_rr_linear`, `J_rs_linear` clearing certificates | Direct finite-LCM divisibility and powers, including the off-diagonal difference factor. |

The worker confirmed removal of the old expanded-binomial and denominator-power
proof dependencies from the concrete Beukers endpoint and explicit raw receiver.

## Remaining replacement order

| Priority | Retained boundary | Required next native construction |
| --- | --- | --- |
| 1 | Finite coefficient contraction in `linear_int` | A reusable contraction of integer polynomial coefficients with the existing literal monomial endpoint `linear_int_aux`. |
| 2 | `JJ_eq_form` and `double_integral_eq1/2/3` | Reusable Rodrigues integration by parts and the exact rational-involution substitution, instantiated with the actual integrands and measures. |
| 3 | `JENN_eq_triple`, `J_ENN_rr`, `J_rr`, `J_rs` | An actual integral-to-series bridge sharing monomial evaluation and base mass, with exact indices and normalization. |
| Separate provenance track | Historical AHVR provider application | Exact cross-package input identification and application of the historical provider with its AHVR premise preserved. |

The following details distinguish the completed arithmetic cuts from the
remaining analytic and provenance work.

### 1. Verified integer Hasse derivative

For the integer polynomial

\[
Q_n=\operatorname{hasseDeriv}_n\bigl(X^n(1-X)^n\bigr),
\]

Mathlib at the pinned revision supplies `factorial_smul_hasseDeriv`,
`hasseDeriv_coeff`, `natDegree_hasseDeriv_le` and `iterate_derivative_map`.
The important bridge is equality of the image of `Q_n` with the original
real `shiftedLegendre n`, not merely a new polynomial definition. The degree
bound gives the exact existing integer-coefficient witness in `range (n+1)`.
This removes `shiftedLegendre_eq_sum` and the explicit iterated-derivative
sum from the coefficient-integrality dependency chain; the worker checked
the complete selected proof closure.

The three fixed-slice compact integrability proofs also received their direct
polynomial-continuity replacements. Their proofs hold for every fixed z and
use a denominator lower bound on the compact square. Together with the Hasse
bridge, they remove the expanded formula from the actual selected endpoint's
proof dependencies. Unused compatibility declarations remain available.

### 2. Verified denominator clearing; remaining finite contraction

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

The seven verified weighted-kernel replacements and three fixed-slice cuts supply integrability,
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
