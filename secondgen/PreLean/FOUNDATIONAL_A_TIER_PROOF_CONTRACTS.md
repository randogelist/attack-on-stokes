# Foundational A-Tier identities — detailed Pre-Lean proof contracts

Target: FOUNDATIONAL_A_TIER_DESIRED_IDENTITIES
Package: secondgen / FoundationalIdentities
Toolchain: Lean 4.33.0
State: source-prepared, not compiled

This file records the exact Lean-facing proof contract for each frozen identity. It is the handoff specification for later native-worker formalization. It deliberately distinguishes the generic theorem from application-specific analytic adapters.

## A1 — Euler homogeneous identity

Module: `PreLean.Foundations.A1EulerHomogeneous`

Public theorem contract:

```lean
theorem euler_homogeneous
    {R σ : Type*} [CommSemiring R] [Fintype σ]
    (p : MvPolynomial σ R) (d : ℕ)
    (hp : p.IsHomogeneous d) :
    (∑ i : σ, X i * pderiv i p) = d • p
```

Source route: pinned `Mathlib.RingTheory.MvPolynomial.EulerIdentity`, theorem `MvPolynomial.IsHomogeneous.sum_X_mul_pderiv`.

Proof: direct theorem reuse. For general P, decompose into homogeneous components `P = ∑ d, homogeneousComponent d P`; conclude `∑ i X_i ∂ᵢP = ∑ d d • P_d`. Do not claim `= P` unless degree one.

## A2 — Bell-polynomial analytic jet reconstruction

Module: `PreLean.Foundations.A2BellJets`

Formal layers:

1. Define the complete exponential Bell polynomial family `B_m` by a total recurrence, with `B_0=1` and `B_(m+1)=D(B_m)+X_1 B_m`, where the total derivative sends `X_j` to `X_(j+1)`.
2. Prove uniqueness of a sequence satisfying this recurrence by natural-number induction.
3. For a function `f` with `HasDerivAt f (f*u') z` and a compatible finite jet `u_j`, prove by induction `iteratedDeriv m f z = f z * B_m(u_1,...,u_m)`.
4. Specialize to a local logarithm only when `f` is nonzero. The algebraic differential recurrence itself does not require a global logarithm.

Exact recurrence contract currently exposed:

```lean
def SatisfiesBellRecurrence (B : ℕ → MvPolynomial ℕ ℚ) : Prop := ...
structure BellSequence where
  value : ℕ → MvPolynomial ℕ ℚ
  recurrence : SatisfiesBellRecurrence value
```

Open source obligation: construct the canonical sequence rather than treating `BellSequence` as an assumed input; then prove the analytic adapter. Avoid a recursive definition whose right side refers to an unbounded infinite sum of partial derivatives.

## A3 — finite Gram/Riesz representation

Module: `PreLean.Foundations.A3FiniteGramRiesz`

Generic finite data: finite index types `ι`, `κ`, weights `w : κ → ℝ`, feature vectors `v : ι → κ → ℝ`, and finite support `s`.

Target identities:

```lean
gramMatrix w v s i j = ∑ k ∈ s, w k * v i k * v j k
gramQuadratic w v s c = featureQuadratic w v s c
```

Proof decomposition:

1. Expand the finite matrix quadratic and interchange finite sums using `Finset.sum_comm` / `Finset.sum_mul` / `Finset.mul_sum`.
2. Factor the inner coefficient sum to obtain `∑ k∈s, w k * (∑ i, c i * v i k)^2`.
3. If all weights are nonnegative, the quadratic is nonnegative.
4. If all weights on support are positive and the feature map has trivial kernel on coefficient vectors, the quadratic is strictly positive for nonzero coefficients.
5. The Gram matrix is then positive definite, hence invertible; for target `h`, coefficient vector `c=G⁻¹h` gives the unique Riesz representative.

Reuse `PreLean.Spine.Arithmetic.GPFiniteGram` as the GP-specific instance. Do not duplicate its arithmetic feature definitions.

## A4 — Dirichlet-series derivative expansion

Module: `PreLean.Foundations.A4DirichletSeriesJets`

Generic source theorem already exposed:

```lean
iteratedDeriv m (LSeries a) s = (-1)^m * LSeries (LSeries.logMul^[m] a) s
```

with hypothesis `LSeries.abscissaOfAbsConv a < s.re`. This is a direct adapter to pinned `LSeries_iteratedDeriv`.

Coefficient simplification:

```lean
(LSeries.logMul^[m] (fun _ : ℕ => (1 : ℂ))) n = (Complex.log n)^m
```

Then absorb `(-1)^m` into the coefficient to obtain `(-Complex.log n)^m`. For the zeta specialization, identify `riemannZeta` with the constant-one L-series on `1 < s.re`, then transport iterated derivatives by local equality on that open half-plane.

Source files inspected: `Mathlib.NumberTheory.LSeries.Basic`, `Deriv`, `RiemannZeta`. Existing bridge: `GP_ZETA_LSERIES_BRIDGE.md`.

## A5 — finite exponential-logarithmic separation

Module: `PreLean.Foundations.A5ExponentialLogSeparation`

Correct finite indexing is by distinct pairs `(αᵢ,mᵢ)`, not distinct α alone. Several logarithmic orders may share one decay exponent.

Target theorem:

```lean
theorem finite_exp_log_separation
  (hpair : DistinctPair s α m)
  (hunbounded : U.Infinite)
  (hvanish : ∀ n ∈ U, 2 ≤ n → row s c α m n = 0) :
  ∀ i ∈ s, c i = 0
```

Proof: group equal α values; choose the smallest active α and largest active m; multiply by `n^α/(log n)^m`; use `n^{-δ}(log n)^r → 0` for δ>0 along the unbounded set U. Remove the leading pair and induct on the finite support. Prime-row specialization uses infinitude/unboundedness of primes.

Complex exponents are outside this theorem; oscillatory cancellation requires a separate statement.

## A6 — finite complex atomic Stieltjes representation

Module: `PreLean.Foundations.A6AtomicStieltjes`

Countable data contract: `weight : ℕ → ℂ`, `location : ℕ → ℝ`, `0 ≤ location n ≤ 1`, and `Summable (fun n => ‖weight n‖)`.

Target transform and moment:

```lean
H z = ∑' n, weight n / (1 - z * (location n : ℂ))
m j = ∑' n, weight n * (location n : ℂ)^j
H z = ∑' j, z^j * m j   -- for ‖z‖ < 1
```

Proof: on each closed subdisk ‖z‖≤r<1, prove `‖1-zx‖ ≥ 1-r` for x∈[0,1]. Dominate each summand by `‖weight n‖/(1-r)` to get locally uniform convergence. Expand the geometric series and interchange the absolutely convergent double sum. For locations `x_n=n⁻²`, isolate the n-th pole and compute residue `-weight_n/x_n` (equal to `-n² weight_n` for x_n=n⁻²). If locations repeat, combine weights at equal atoms before asserting a pole residue.

## A7 — Hausdorff moment determinacy

Module: `PreLean.Foundations.A7HausdorffMoments`

Target: if μ is a finite complex Borel measure on [0,1] and `∫ x^j dμ=0` for all j≥0, then μ=0.

Proof decomposition:

1. Define the continuous linear functional `L(f)=∫ f dμ` on `C([0,1],ℂ)` and prove boundedness by `‖L f‖ ≤ ‖f‖∞ * ‖μ‖`.
2. Every polynomial is a finite linear combination of monomials, so the moment hypothesis gives `L p=0` for every polynomial.
3. Use complex Stone–Weierstrass / polynomial density on [0,1] to approximate each continuous f uniformly.
4. Continuity gives `L f=0` for every continuous f.
5. Apply uniqueness in the Riesz representation theorem for finite complex measures.

Current module exposes the continuous-test-function annihilator interface. Exact pinned Riesz-measure uniqueness API must be inspected before writing the final theorem proof.

## A8 — heat-resolvent Laplace identity

Module: `PreLean.Foundations.A8HeatResolvent`

For finite complex μ on [0,1], define `R(w)=∫ exp(-w*x) dμ(x)` for complex w and `H(z)=∫ (1-z*x)⁻¹ dμ(x)` for ‖z‖<1.

Target:

```lean
H z = ∫ t in Ioi 0, exp(-t) * R (-z*t) ∂t
```

Proof: scalar kernel `∫₀∞ exp(-(1-zx)t)dt=(1-zx)⁻¹`, since `re (1-zx) ≥ 1-‖z‖ > 0`. Bound the joint integrand by `exp(-(1-‖z‖)t)` times the finite total variation of μ; apply Fubini. For finite atomic μ, prove first by finite-sum interchange and the scalar integral.

## A9 — resolvent derivative and trace-class hierarchy

Module: `PreLean.Foundations.A9ResolventTraceJets`

General theorem target for closed densely defined A:

```lean
R z = (z • 1 - A)⁻¹
deriv R z = -R z * R z
iteratedDeriv m R z = (-1)^m * m! • R z^(m+1)
```

Proof: derive the first derivative from the resolvent identity in operator norm; induct using the product rule and commutation of R with its powers.

Trace-class specialization: for normal discrete spectrum λⱼ, assume locally uniform summability of `∑ⱼ ‖z-λⱼ‖^(-q)` for q≥2. Then `R(z)^q` is trace-class and its trace is the absolutely convergent eigenvalue sum. Do not assert an ordinary trace for q=1 without trace-class summability or an explicitly normalized regularization.

## A10 — Fredholm determinant first variation

Module: `PreLean.Foundations.A10FredholmVariation`

Finite-dimensional first layer:

```lean
determinantCurve K t = Matrix.det (1 + t • K)
HasDerivAt (determinantCurve K) (Matrix.trace K) 0
```

Proof: Jacobi's determinant derivative formula at identity, or a direct permutation expansion showing the coefficient of t in `det(I+tK)` is `trace K`.

Trace-class extension target: for trace-norm differentiable K(t) with I+K(t) invertible, `d/dt log det(I+K(t)) = trace((I+K(t))⁻¹ K'(t))`. Requires a trace-class Fredholm determinant and trace-norm continuity/differentiability. Do not claim this extension from a finite matrix theorem. Hilbert–Schmidt operators require det₂ and its correction.

## Module completion and evidence

All ten source modules exist and are registered in the opt-in `FoundationalIdentities` library. The default target remains `SecondgenPreLean`. The package remains pinned to Lean 4.33.0 and the existing NativeMathlib433 path dependency.

Preparation is not compilation. No Lean/Lake/kernel execution, worker submission, CI request, or AX promotion is included in this report.

Preparation sign criterion: each identity has a source module, explicit mathematical contract, dependency/API route, proof decomposition, and honest open boundary. This report completes that source-preparation specification for 10/10 identities.
## Pre-fix round 1 — source-contract corrections

Before native compilation, the source interfaces were statically reviewed and corrected:

- A3 now records the exact finite Gram expansion identity and the feature-map injectivity condition needed for strict positivity. This prevents conflating positive semidefiniteness with positive definiteness.
- A5 indexes distinct exponent-degree pairs `(alpha,m)`, allowing multiple logarithmic orders at a common decay exponent.
- A6 now states the denominator estimate with separate hypotheses and records the summable uniform-majorant requirement on each closed subdisk. Repeated atom locations must be combined before residue claims.
- A7 now defines actual monomial test functions in `C([0,1], ℂ)` and their annihilation condition; it no longer uses a tautological conclusion alias.
- A9 now ties the derivative law to a two-sided inverse-family contract and uses a summable local majorant for the trace-class spectral specialization.
- A10 removes the unconstrained Fredholm provider placeholder. The only immediate theorem target is the finite-dimensional Jacobi identity at the identity; the trace-class extension remains an explicit library/API gap.

Static source checks also confirmed the relevant pinned import paths for A3 matrix positive-definiteness, A7 FunProp, A9 iterated derivatives, and A6 infinite sums. The exact A4 `LSeries_iteratedDeriv` statement was inspected in the pinned source.

This is a source-level pre-fix pass only. No Lean/Lake execution was performed; all syntax and elaboration remain unverified until the authorized native worker build.
## Pre-fix round 2 — theorem-boundary and edge-case audit

Second-pass corrections and clarifications:

- A1: the general graded Euler target now requires each component to be homogeneous of its own degree, vanishes above total degree, and sums back to the original polynomial. The homogeneous theorem remains a direct Mathlib adapter.
- A2: the analytic evaluation target now explicitly transports rational Bell coefficients through `algebraMap ℚ ℂ`. The recurrence, uniqueness theorem, and analytic jet theorem are separate obligations.
- A3: the source now exposes the Gram expansion identity, feature injectivity, and strict positivity of weights as separate hypotheses. The Riesz coefficient vector is specified by the inverse Gram matrix.
- A4: the exact pinned L-series derivative formula is retained with the sign `(-1)^m`; the constant-one zeta specialization remains separate.
- A5: the unbounded-row condition is explicit, and the asymptotic decay lemma is isolated. The indexing is by distinct pairs `(α,m)`.
- A6: repeated atom locations are explicitly allowed in the data, but residue statements must aggregate all weights at the same location. The disk majorant is uniform on `‖z‖≤r<1`.
- A7: monomial test functions are actual continuous maps on `[0,1]`; moment annihilation and all-test annihilation are distinct propositions. The Stone–Weierstrass and Riesz measure adapter remain open.
- A8: the sign convention remains `R(-z*t)` for the heat transform `R(w)=∫exp(-w*x)dμ(x)`. The scalar Laplace integral, finite atomic interchange, and measure-valued Fubini proof are separate layers.
- A9: the resolvent family is now restricted to an open set and records both left and right inverse identities. The spectral majorant is uniform on compact subsets avoiding the spectrum.
- A10: the tautological provider structure was removed. The module now contains only the finite-dimensional Jacobi-at-identity target; the trace-class Fredholm extension remains an explicit external API gap.

Static source/API review:

- A1 pinned EulerIdentity theorem signature was inspected.
- A4 pinned `LSeries_iteratedDeriv` signature and `logMul` definition were inspected.
- A3 matrix positive-definiteness import path exists in NativeMathlib433.
- A6 infinite-sum import path exists in NativeMathlib433.
- A7 continuous-map and FunProp import paths exist in NativeMathlib433.
- A9 iterated-derivative and normed-algebra import paths exist in NativeMathlib433.
- No trace-class Fredholm determinant API was identified; A10 is staged honestly at finite dimension.

Round 2 is static preparation only. No Lean/Lake/kernel execution was performed, so no claim of elaboration or compilation is made.
## Pre-fix round 3 — analytic-domain and representation audit

Third-pass corrections:

- A2: added a local logarithm chart `f = exp ∘ g`, explicit compatibility `u_j = g^(j+1)`, and the variable convention mapping `X_0` to zero and `X_(j+1)` to `u_j`. This removes ambiguity in Bell-polynomial evaluation.
- A6: finite and countable kernels now use real support locations in [0,1] consistently. The countable transform has an explicit per-term majorant target; absolute moment summability is separated from local uniform transform convergence. Repeated atoms remain allowed, with aggregate residues.
- A7: added the actual polynomial subspace as the span of restricted monomials. Moment vanishing, polynomial annihilation, polynomial density, and annihilation of all continuous tests are now four distinct layers.
- A8: changed finite kernels to real support locations and stated the scalar Laplace majorant with all variables and domain assumptions explicit: x∈[0,1], t≥0, ‖z‖<1. The Fubini proof uses exp(-(1-‖z‖)t).

Cross-module consistency:

- A6 and A8 now share the same real compact support convention [0,1].
- A2 explicitly indexes the Bell variables by derivative order, avoiding an off-by-one ambiguity.
- A9 remains on an open resolvent domain and does not assert an ordinary trace for the first resolvent.
- A10 remains finite-dimensional at its first proof layer; the infinite-dimensional trace-class extension is not smuggled into the contract.

Remaining mathematical proof obligations are unchanged in status: this round sharpens hypotheses and proof architecture but does not discharge the Stone–Weierstrass, Fubini, trace-class, Bell induction, or Jacobi proof obligations.
## Pre-fix round 3 — final source/API check

An additional pinned-source check found that A8's integral target should explicitly import the Bochner integral API. `Mathlib.MeasureTheory.Integral.Bochner.Basic` exists in the inspected NativeMathlib foundation and is now imported by A8.

Third-pass source state:

- A2's local-log chart, derivative-indexed Bell coordinates, and `eval₂` coefficient transport are explicit.
- A6's finite and countable Stieltjes kernels consistently use real support in [0,1], with termwise majorant and moment-summability obligations separated.
- A7's polynomial test subspace is the span of restricted monomials; the density theorem and complex Riesz measure uniqueness remain separate.
- A8 has the explicit Bochner integral import and the full scalar majorant statement.
- A9's inverse family is restricted to an open domain and its spectral summability is locally uniform on compacta.
- A10 has no theorem-shaped placeholder for the Fredholm extension.

Remaining caveat: this is static source preparation, not elaboration. The exact syntax and API compatibility of all modules still require the authorized native build.
## Pre-fix round 4 — package integration seam

Added `secondgen/FoundationalIdentities.lean` as an aggregate import of the ten modules under their actual Lake module paths `PreLean.Foundations.*`. The opt-in `FoundationalIdentities` library now includes this aggregate module in its globs, in addition to the ten individual modules.

Integration checks:

- Aggregate import names match the package's existing `PreLean.*` module namespace convention.
- All ten individual module globs remain registered.
- The aggregate import is included only in the opt-in `FoundationalIdentities` library.
- `defaultTargets = [SecondgenPreLean]` remains unchanged.
- No package dependency, Lean toolchain pin, or existing source target was changed.

This adds a single integration seam for a later native build. It does not assert that the imported modules elaborate; only an authorized native worker build can establish that.
## Pre-Lean correction round 4 — diagnostics-driven API alignment

Corrections are based on the exact Leaner 4.33.0 compiler messages from the prior disjoint batch:

- A2: removed the unresolved `MvPolynomial.eval₂` constant from the theorem contract. Replaced it with an explicit `JetEvaluation` ring-hom interface carrying the required generator values. The actual `eval₂`/`eval₂Hom` adapter remains a separate pinned-API obligation rather than a false assumption about its exported name.
- A5: replaced real-power application with `Real.exp (-α * Real.log n)`. This is the positive-base identity `n^{-α}` for n>0 and avoids the unsupported `HPow ℝ ℝ` instance path. The row theorem is only used for n≥2.
- A6: changed the countable sums to `tsum (fun n => ...)`, removing the parser ambiguity from typed `∑'` binders. Added the explicit complex topology instance.
- A7: added the real topological-ring and topology basics imports so the subtype `[0,1]` receives its induced topology before forming `C([0,1],ℂ)`.
- A8: added the real topological-ring, measure topology, and interval-integral modules to supply the real Borel/volume `MeasureSpace` context required by the set integral.
- A9: changed the explicit prerequisite to `[SeminormedRing A]`, which is the actual premise required by `NormedAlgebra ℂ A`; this also supplies the normed additive structure for derivative calculus.
- A10: removed the unresolved `Matrix.det` and `Matrix.trace` constants from the core module. The finite Jacobi contract now accepts determinant and trace maps as explicit parameters. Their concrete Matrix adapters must be proved in a separate module after the exact pinned declarations are established.

These are interface repairs, not proof completions. A2, A3, A5–A10 still contain theorem obligations represented as definitions/contracts; none is promoted to a proved theorem by this round.