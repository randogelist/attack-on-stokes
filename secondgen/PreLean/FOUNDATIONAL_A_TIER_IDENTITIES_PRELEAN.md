# Foundational A-Tier identities — Pre-Lean source register

Target: FOUNDATIONAL_A_TIER_DESIRED_IDENTITIES
Package: secondgen
Toolchain pin: Lean 4.33.0
Foundation: existing NativeMathlib433
Status: source prepared; not compiled; no worker submitted.

## Frozen policy

All ten identities remain A-TIER-DESIRED. This is a preparation label, not AX, BX, a proof, or a worker result.

The new Lake library FoundationalIdentities is opt-in. The package defaultTargets = [SecondgenPreLean] is unchanged. The new library is not included in the default build and no dependency or provider pin is changed.

No source file contains sorry, admit, axiom, or an unapproved conjectural provider. Where an analytic proof is not yet source-ready, the module records definitions/contracts only and explicitly leaves the theorem obligation open.

## Module map

| ID | Module | Prepared content | Remaining source obligation |
|---|---|---|---|
| A1 | A1EulerHomogeneous.lean | Direct adapter to pinned Mathlib MvPolynomial.IsHomogeneous.sum_X_mul_pderiv | Static import/build check |
| A2 | A2BellJets.lean | Total Bell-sequence recurrence contract; canonical sequence and first values remain to be constructed | Prove recurrence gives analytic derivative-composition identity |
| A3 | A3FiniteGramRiesz.lean | Weighted finite Gram matrix, feature quadratic, matrix quadratic, Riesz coordinate data | Prove sum-of-squares expansion; derive positive definiteness from feature independence; solve G c = h |
| A4 | A4DirichletSeriesJets.lean | Logarithmic coefficient sequence and weighted summability interface | Complete LSeries_iteratedDeriv adapter and termwise derivative theorem |
| A5 | A5ExponentialLogSeparation.lean | Finite exponential-polynomial row and distinct-exponent predicate | Prove decay limit and finite leading-term descent |
| A6 | A6AtomicStieltjes.lean | Finite atomic Stieltjes transform and moments | Extend to absolutely summable countable complex atomic measures; prove local uniform expansion and residues |
| A7 | A7HausdorffMoments.lean | Moment-sequence and vanishing-moment input boundary | Inspect complex finite-measure Riesz uniqueness API; prove polynomial-density argument |
| A8 | A8HeatResolvent.lean | Finite atomic heat and resolvent kernels | Prove Laplace identity; extend by Fubini to finite complex measures |
| A9 | A9ResolventTraceJets.lean | Separates general resolvent derivatives from trace-class specialization | Import and prove operator-norm resolvent derivative; establish local trace-norm summability |
| A10 | A10FredholmVariation.lean | Explicit determinant contract boundary; no unsupported determinant API asserted | Source-inspect trace-class Fredholm determinant; otherwise prepare finite-dimensional Jacobi layer and retain full theorem as library gap |

## Exact reusable source already found

### A1 — Euler identity

The pinned source contains Mathlib.RingTheory.MvPolynomial.EulerIdentity and theorem MvPolynomial.IsHomogeneous.sum_X_mul_pderiv. The new module is a thin namespace adapter. This is the most source-complete identity in the batch.

### A4 — Dirichlet derivative expansion

The existing inspected bridge is secondgen/PreLean/GP_ZETA_LSERIES_BRIDGE.md. The pinned Mathlib route identified there is Mathlib.NumberTheory.LSeries.Basic, Mathlib.NumberTheory.LSeries.Deriv, Mathlib.NumberTheory.LSeries.RiemannZeta, LSeries_iteratedDeriv, LSeries.logMul, and LSeries_smul. The zeta specialization is source-planned, not a compiled adapter.

### A3 — reuse, do not duplicate

The existing secondgen/PreLean/Spine/Arithmetic/GPFiniteGram.lean already defines the GP finite feature, Gram entries, Gram quadratic and a nonnegativity theorem. The new generic A3 module is intended to extract the finite weighted Gram/Riesz abstraction and then adapt the GP construction to it.

## Required mathematical distinctions

1. A1 applies to homogeneous polynomials. For a general polynomial, decompose into homogeneous components; do not state dP(x)[x] = P(x) without degree one.
2. A3 requires linear independence for strict positive definiteness and unique Gram-coordinate Riesz representation. Dependent features give only positive semidefiniteness.
3. A4 requires weighted absolute convergence on a strictly smaller half-plane for every derivative order used.
4. A5 as written is for real distinct decay exponents. Complex exponents require an additional oscillatory separation argument.
5. A6 uses complex measures; positivity is not assumed.
6. A7 is uniqueness for finite complex Borel measures, not only positive measures.
7. A8 uses R(-z t) with R(t)=integral exp(-t x) dmu(x). The sign is essential.
8. A9 never takes an ordinary trace of a first resolvent unless it is trace-class. The first-resolvent trace requires separate canonical regularization.
9. A10 ordinary det(I+K) requires trace-class K. Hilbert-Schmidt K requires det_2 and its correction.

## Dependency order

1. A1 and A2: algebraic polynomial and jet layer.
2. A3: finite linear algebra / Gram layer.
3. A4 and A5: arithmetic-series and finite separation layer.
4. A6, A7, A8: finite-measure and transform layer.
5. A9: operator resolvent layer.
6. A10: determinant variation, depending on A9 and a verified determinant API.

A1 can be formalized independently. A2 recurrence can be formalized before its analytic adapter. A3 finite algebra can be formalized before the GP measure limit. A4 must not import OZDI or a conjectural prime admission. A6–A8 must not import the xi zero measure. A9–A10 must remain generic operator theory.

## Execution and evidence

- Source files were published to main.
- Lake registration was added only as an opt-in library.
- SecondgenPreLean remains the default target.
- No Lean, Lake, or kernel command was run.
- No CI request was created.
- No worker assignment or compiler authorization was inferred.
- No AX or A-Tier-verified status is claimed.
- All source modules remain pre-Lean candidates until an authorized native E-worker build is explicitly assigned and returns diagnostics.

Branch: main
Observed source base before this batch: facced12495082bcb26037625225402f5115f189