# Zeta-seven local admission spine

Branch: main  
Target: B-Tier

The spine implements dual concurrent intermediate submission: distinct
modules are paired on workers 01 and 02 in one scheduler push. Within each
dependency batch, all selected edges are published, read back, and submitted
before bridge construction begins. Every bridge is constructed only after
all its prerequisite source endpoints exist at an exact published revision.
The current record contains eight edges, eight bridges and sixteen immutable
requests across eight same-push pairs. Native execution/results are UNKNOWN.

## Dependency graph

```mermaid
flowchart TD
  E01["E01 Integer lattice"] --> B01["B01 Polynomial contraction"]
  E02["E02 Quadratic decay"] --> B01
  E03["E03 Factor bounds"] --> B02["B02 Square budget contraction"]
  E04["E04 Integer square budget"] --> B02
  B01 --> B03["B03 Zeta-seven receiver"]
  B02 --> B03
  B01 --> B04["B04 Finite denominator bound"]
  B02 --> B04
```

## Source endpoints

| Node | Module | Public endpoint |
|---|---|---|
| E01 | PolynomialLattice | rational_polynomial_floor; irrational_of_small_polynomials |
| E02 | QuadraticDecay | pow_mul_exp_neg_sq_lt_one; quadratic_decay_threshold |
| E03 | FactorBudget | contraction_of_log_bounds |
| E04 | SquareBudget | log_le_of_square_budget; half_margin_balance; half_margin_pos |
| B01 | PolynomialBridge | ne_fraction_of_quadratic_decay; irrational_of_cofinal_quadratic_decay |
| B02 | SquareBudgetBridge | contraction_at_square_budget; cofinal_decay_of_square_budgets |
| B03 | ZetaSevenBridge | zeta7_irrational_of_cofinal_square_budgets |
| B04 | DenominatorBridge | denominator_lower_bound_of_square_budget |

Each edge imports Mathlib only. B01 imports E01/E02; B02 imports E03/E04;
B03 and B04 each import B01/B02. Namespaces are `Zeta7Spine.<Module>`.

## Mathematical interfaces

Put
`A0 = 25493/72000`, `B0 = 1123/3240`, and
`c0 = 4837/1296000 > 0`. E04 records the exact identity
`c0 = (A0-c0)-B0`.

For a positive integer L, the exact finite square budget
`L^2 <= 2^(k^2)` gives `log L <= B0*k^2`.
Together with `f > 0`, `v = f*L`, and
`log f <= -(A0-c0)*k^2`, B02 gives
`0 < v <= exp(-c0*k^2)`.

E01 supplies the rational lattice floor:
if `p : Z[X]`, `degree p <= k`, `b > 0`, and `p(a/b) != 0`,
then `1 <= abs(p(a/b))*b^k`.
E02 shows that the quadratic exponential bound beats this floor past the
explicit logarithmic threshold.

B03 combines these facts for Mathlib's actual
`(riemannZeta (7 : Complex)).re`. The polynomial realization, positivity,
eventual analytic bound, and cofinal exact square budgets remain explicit
theorem arguments. The receiver does not construct those inputs.

B04 is finite: with one qualifying index `k > 0`, an integer polynomial of
degree at most k, and the factorization and square-budget estimates above,
any representation `x = a/b` with integer `b > 0` must satisfy
`exp(c0*k) <= b`. A single certificate therefore excludes a finite
denominator range. Irrationality uses the cofinal supply in B03.

## Submission and evidence

[Admissions.json](Admissions.json) records exact source revisions, dependency
existence gates, immutable request IDs, assigned workers, and same-push pairs.
The first four pairs are E01/E02, E03/E04, B01/B02, then B03/B04. Paired publication
requests parallel native execution; actual worker pickup order and overlap
are not inferred.

The requested marker `!=!` means **source bridge built and published** in
this batch. It is always accompanied by its evidence state. Source readback
establishes endpoint presence in source; it does not establish successful
elaboration or a compiled declaration.

Native states remain UNKNOWN until exact request-bound observations arrive.
A submitted request is not a queued/running/finished observation. A native
work pass, final certification, database admission, and published binary are
separate evidence gates.

## Remaining supply

The actual determinant-family cofinal square budget remains open. The
polynomial realization and eventual analytic estimates also require their
own native formal providers before the actual-zeta receiver can be applied.
No `axiom`, omitted proof, or assumed irrationality closes these inputs.

Lean remains pinned to 4.33.0 and Mathlib to
db584cd6d46c92f209a44c0f1c829460d327499d. The existing default package target and
project goal remain unchanged. No assistant-local Lean/Lake/kernel execution,
explicit hashing, or CI state polling was performed.

## Continuation: construct the polynomial inputs

The next edge loop consists of two independent Mathlib-only modules:

| Node | Module | Constructed endpoint |
|---|---|---|
| E05 | CanonicalNormalization | Exact coefficient-denominator LCM, integer polynomial, least-clearing theorem, degree and evaluation identities, positivity-preserving leading normalization |
| E06 | AffineMomentDeterminant | Finite Bernoulli/residue moment matrices, rational determinant, degree bound, top and constant coefficients, evaluation through the determinant |

Their connections to the existing receivers are:

```mermaid
flowchart TD
  E05["E05 Canonical normalization"] --> B05["B05 Constructed finite certificate"]
  E06["E06 Explicit moment determinant"] --> B05
  B04["B04 Denominator receiver"] --> B05
  E05 --> B06["B06 Constructed zeta-seven receiver"]
  E06 --> B06
  B03["B03 Zeta-seven receiver"] --> B06
```

B05 is `NormalizedFiniteBridge.denominator_lower_bound_of_constructed_moment`.
B06 is `NormalizedCofinalBridge.zeta7_irrational_of_constructed_moment_budgets`.
They construct the integer polynomial and its exact value identity from the
finite input data. They do not receive an arbitrary Q or assume its
factorization at the target.

The exact split `D(F)=Llarge*Lsmall` is preserved, with
`F=Delta/abs(leadingCoeff Delta)`. The analytic factor is
`F(x)*Llarge`; only Lsmall is subject to the square budget. Positivity of
both integer factors follows from the positive canonical denominator and
the split.

[Moment construction](MOMENT_POLYNOMIAL_CONSTRUCTION.md) proves the finite
partial-fraction and Vandermonde identities on paper and states their
current formalization boundary.
[Content recovery](CONTENT_RECOVERY_RATE.md) gives the equivalent primitive
integer normalization, an exact gcd form of the small-prime certificate,
and the necessary recovery rate across the growing filter-prime set.

The explicit constructors do not prove the positive-integral identification,
the eventual analytic estimate, or the actual cofinal arithmetic budget.
All native result states are retained in the ledger without promotion.

Continuation pair 5 submits E05/E06 together; pair 6 submits B05/B06 together.
All twelve immutable publications are acknowledged and read back. Native
execution/results remain UNKNOWN for this recorded batch.


## Continuation: derive the finite identities

The third dependency batch publishes and submits the two independent edges
before constructing either bridge:

| Node | Module | Proved source endpoint |
|---|---|---|
| E07 | LagrangeRemainder | Exact monic-division remainder and residue-cofactor identity; explicit node denominator nonzero |
| E08 | WeightedVandermonde | Weighted-Hankel factorization, exact signed residue cancellation, nonsingularity |
| B07 | PartialFractionBridge | Actual constructor's cleared and rational pointwise partial fractions |
| B08 | LeadingCoefficientBridge | Exact signed top coefficient, degree and leading coefficient; separated weight-polynomial magnitude |

```mermaid
flowchart TD
  E07["E07 Lagrange remainder"] --> B07["B07 Actual partial fractions"]
  E06["E06 Actual moment determinant"] --> B07
  E06 --> B08["B08 Actual leading coefficient"]
  E08["E08 Weighted Vandermonde"] --> B08
```

E07/E08 are published at `f3324a4b6c5bae73df241a6316e6d0dbeb100f3e`. E06/E07/E08 were
read back exactly there, and both edge requests were acknowledged, before
B07 or B08 was constructed. The bridges are published at `1bd448829a56a509fc2af93fe10f773b0be406ee`.
Every new source file and request was read back exactly.

- `B07 !=!` — SOURCE BUILT, PUBLISHED, EXACT READBACK.
- `B08 !=!` — SOURCE BUILT, PUBLISHED, EXACT READBACK.

Pair 7 submits E07/E08 together at scheduler revision
`7988f613b39a85200415128932f2b7b4cb52bf13`; pair 8 submits B07/B08
together at `20a10ec6256c06773a6822881ef44116b506ec7f`.
No queue, running, terminal, native pass, or certification state is inferred.

The partial-fraction bridge does not receive a decomposition as a premise.
The leading-coefficient bridge does not receive a nonsingular slope matrix
as a premise: positive distinct poles and numerator nonvanishing prove it.
For the prescribed weight polynomial, finite separation supplies that
nonvanishing. All finite algebra includes the zero-dimensional case.

### New paper result and rational seed interface

[Signed atomic positivity](SIGNED_ATOMIC_POSITIVITY.md) proves that, for fixed
admissible W and D with a nonzero parameter perturbation, joint positivity
of every ordinary and shifted moment matrix identifies X=zeta(7) uniquely.
The proof transfers a square-root exponential moment to a hypothetical
Stieltjes representing measure, then obtains a Fourier/cosh contradiction
unless X is the actual zeta value. The associated finite positivity intervals
are nested, become compact, and shrink to that value. Their endpoints have
algebraic degree at most the fixed number of active poles.

A finite rational exclusion certificate is a nonzero rational polynomial p,
a rational q and epsilon in {0,1} for which
`mu_q(W*t^epsilon*p^2/D) <= 0`. The actual positive integral then proves
q != zeta(7). Every unequal rational q has a strict negative integer-polynomial
certificate, but this completeness statement does not prove that every
rational q is unequal. The one-pole symbolic example q=1, W=1, D=t+4, p=1
has value -5/12. Both constant tests also give an explicit enclosure of
width 7/(12*j^8).

These are paper derivations. The increasing matrix dimension holds W,D
fixed and supplies no uniform height/content bound for the original growing
family. Formal positive-integral identification and the actual cofinal
small-prime budget remain open. No assistant-local execution or CI-state
polling was performed.
