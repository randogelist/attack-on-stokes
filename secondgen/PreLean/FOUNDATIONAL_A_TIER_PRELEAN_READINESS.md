# Foundational A-Tier identities — Pre-Lean readiness report

**Branch:** main
**Target:** FOUNDATIONAL_A_TIER_DESIRED_IDENTITIES
**Package:** secondgen
**Lean pin:** leanprover/lean4:v4.33.0
**Mathlib foundation:** NativeMathlib433 (existing local path dependency)
**Classification:** PREPARED_SOURCE_INTERFACES; NOT COMPILED

## Completion criterion

An identity is marked PRE-LEAN-PREPARED when its source module exists, its mathematical scope and hypotheses are explicit, its intended Lean interface is recorded, the pinned source/API route is identified where available, and unresolved proof obligations are stated without `sorry`, `admit`, `axiom`, or a theorem-shaped false proof. This status is preparation only; it is not compilation or A-Tier verification.

## Ten-identity readiness

| ID | Source module | Prepared interface | Proof route / remaining obligation |
|---|---|---|---|
| A1 | `Foundations/A1EulerHomogeneous.lean` | `euler_homogeneous` adapter | Reuses pinned `Mathlib.RingTheory.MvPolynomial.EulerIdentity`, theorem `MvPolynomial.IsHomogeneous.sum_X_mul_pderiv`. Only native static/build confirmation remains. |
| A2 | `Foundations/A2BellJets.lean` | Bell recurrence predicate and `BellSequence` carrier | Construct canonical recurrence sequence (well-founded/finite combinatorial construction), prove uniqueness, then prove analytic jet identity by induction using `f'=fu'`. |
| A3 | `Foundations/A3FiniteGramRiesz.lean` | Generic weighted Gram matrix, feature quadratic, matrix quadratic, positive-definite Riesz data | Prove double-sum = sum-of-squares identity; strict positivity from positive weights and feature independence; solve finite Gram system via positive-definite invertibility. Existing GPFiniteGram is reused as application adapter. |
| A4 | `Foundations/A4DirichletSeriesJets.lean` | `logCoefficient`, weighted summability record, exact `lseries_iteratedDeriv` adapter | Pinned `Mathlib.NumberTheory.LSeries.Deriv` source inspected; `LSeries_iteratedDeriv` has exact derivative identity. Finish constant-one zeta specialization and coefficient simplification using `logMul`. |
| A5 | `Foundations/A5ExponentialLogSeparation.lean` | Finite row, distinct `(alpha,m)` pair condition, nontrivial coefficient and unbounded-row predicates | Prove `n^{-δ}(log n)^r→0`; group equal alpha and descend from largest m; apply along any unbounded row set, including primes. |
| A6 | `Foundations/A6AtomicStieltjes.lean` | Finite transform/moments and countable `AtomicData` with absolute summability | Prove denominator bound on each closed subdisk; Weierstrass M-test; geometric expansion and termwise moment series; residues at isolated square poles. |
| A7 | `Foundations/A7HausdorffMoments.lean` | Continuous test-function space and dense-subspace annihilator interface | Identify pinned complex Riesz representation/measure uniqueness interface; polynomial density in `C([0,1],ℂ)`; continuity extends annihilation from polynomials to all tests. |
| A8 | `Foundations/A8HeatResolvent.lean` | Finite atomic heat and resolvent kernels | Prove scalar Laplace kernel `∫₀∞ exp(-(1-zx)t)dt=(1-zx)⁻¹`; finite-sum interchange; extend to finite complex measures by Fubini using `exp(-(1-|z|)t)`. |
| A9 | `Foundations/A9ResolventTraceJets.lean` | Complex normed-algebra first-resolvent and iterated-jet law; spectral inverse-power summability interface | Derive `R'=-R²` from resolvent identity; induct on derivative order; trace-class specialization from local summability of `|z-λ_j|^{-q}`, q≥2. |
| A10 | `Foundations/A10FredholmVariation.lean` | Exact finite-dimensional Jacobi-at-identity endpoint `JacobiAtIdentity`; separated Fredholm variation contract | First prove finite matrix derivative of `det(I+tK)` at zero equals `trace K`; only then investigate trace-class determinant API/extension. Ordinary determinant requires trace-class; Hilbert-Schmidt requires `det₂`. |

## Verified source-level API observations

1. A1: the exact pinned EulerIdentity source exists in NativeMathlib433 and exports `MvPolynomial.IsHomogeneous.sum_X_mul_pderiv`.
2. A4: the pinned `Mathlib/NumberTheory/LSeries/Deriv.lean` source was inspected. `LSeries_iteratedDeriv` states `iteratedDeriv m (LSeries f) s = (-1)^m * LSeries (logMul^[m] f) s` under the abscissa condition.
3. The A3 positive-definite matrix import exists at `Mathlib.LinearAlgebra.Matrix.PosDef` in NativeMathlib433.
4. The A7 continuous-map and topology module paths exist in NativeMathlib433.
5. No usable trace-class Fredholm determinant implementation has yet been source-identified; A10 is therefore deliberately staged through finite-dimensional Jacobi.

## Package registration

`secondgen/lakefile.toml` registers `FoundationalIdentities` as an opt-in library with all ten module roots. `defaultTargets = [SecondgenPreLean]` is unchanged. The existing NativeMathlib433 path dependency and Lean 4.33.0 pin are unchanged.

## Reuse and isolation

- Reuse `secondgen/PreLean/Spine/Arithmetic/GPFiniteGram.lean`; do not duplicate the GP-specific feature/Gram implementation.
- Reuse `secondgen/PreLean/GP_ZETA_LSERIES_BRIDGE.md` for the zeta specialization of A4.
- Keep generic A1–A10 independent of RH, OZDI, Schanuel, AHVR admission, and all other conjectural providers.
- Keep the Apéry Lean 4.18 package out of this Lean 4.33 package unless a separately reviewed port is prepared.

## Evidence boundary

- Source modules: 10/10 present and read back.
- Opt-in Lake registration: present and read back.
- Preparation/readiness report: present and read back.
- No Lean or Lake execution was performed.
- No kernel audit was performed.
- No native worker request was submitted.
- No CI/GitHub polling or status check was performed.
- No AX promotion or A-Tier proof claim is made.

**Preparation sign:** PRE-LEAN-PREPARED — 10/10 source interfaces and proof plans are present. This sign does not mean compiled or kernel-verified.
## Preparation-completion addendum

Detailed proof contracts for all ten modules have now been published in:
`secondgen/PreLean/FOUNDATIONAL_A_TIER_PROOF_CONTRACTS.md`.

The contracts specify the exact mathematical theorem target, proof decomposition, reusable pinned API where identified, and the remaining formalization boundary for A1–A10. In particular:

- A2 separates the canonical Bell sequence construction from its analytic jet theorem.
- A3 separates the finite Gram sum-of-squares identity, strict positivity, and Riesz solve.
- A5 corrects the indexing to distinct exponent-degree pairs `(alpha,m)`.
- A6 records the countable absolute-summability bound and local-uniform geometric expansion route.
- A7 records the continuous-functional density argument and leaves the exact complex Riesz API open.
- A8 records the Fubini majorant `exp(-(1-‖z‖)t)`.
- A9 separates the general operator-norm resolvent derivative from trace-class spectral summability.
- A10 stages finite-dimensional Jacobi before the trace-class Fredholm extension.

Source readback confirms all ten modules, the opt-in Lake registration, the preparation register, and the detailed proof-contract file are present. No placeholder proof command (`sorry`, `admit`, or `axiom`) is present in the ten Lean source modules.

**Final preparation sign:** PRE-LEAN-PREPARED — 10/10. This means all ten source interfaces and proof contracts are prepared. It does not mean compiled, kernel-verified, AX, or A-Tier-verified.
## Pre-fix round 1

Static source review has been completed for all ten modules. Corrections made:

1. A3: explicit Gram expansion and feature-injectivity contracts added.
2. A5: corrected separation indexing to distinct `(exponent, logarithmic degree)` pairs.
3. A6: denominator bound hypotheses separated; countable transform uniform-majorant requirement made explicit.
4. A7: replaced tautological annihilator aliases with actual continuous monomial test functions and moment-vanishing interface.
5. A9: tied the derivative target to a two-sided inverse-family and made trace-class majorants locally uniform.
6. A10: removed an unconstrained placeholder provider; retained the finite Jacobi theorem target and explicit Fredholm API gap.

Static inspection confirmed the pinned import paths for the new A3, A6, A7 and A9 interfaces, and inspected the exact A4 `LSeries_iteratedDeriv` statement. This does not substitute for elaboration.

Pre-fix result: all ten source modules reviewed; identified contract defects corrected. No Lean/Lake/kernel execution or worker submission was performed. Status remains PRE-LEAN-PREPARED, not compiled or A-Tier-verified.
## Pre-fix round 2 — completed

Second-pass review strengthened the source contracts for A1, A2, A3, A5, A6, A7, A9 and clarified the proof staging for A4, A8 and A10.

Key corrections: general Euler decomposition components must themselves be homogeneous; Bell evaluation transports rational coefficients to complex values; Gram strict positivity requires feature injectivity; exponential-log separation is indexed by distinct exponent-degree pairs; repeated Stieltjes atoms must have their weights aggregated for residue statements; Hausdorff moment vanishing is stated on actual continuous monomial test functions; the resolvent family is restricted to an open resolvent domain; and the Fredholm module contains no tautological provider placeholder.

All ten modules and their opt-in Lake roots remain present. The default target and Lean 4.33.0 package pin are unchanged.

Round 2 evidence: static source and API inspection only. No Lean/Lake/kernel execution, worker submission, or CI request. No compilation or AX status is claimed.
## Pre-fix round 3 — completed

Third-pass audit aligned the analytic domains and representation layers:

- A2 now records the local logarithm chart and the precise Bell-variable derivative indexing.
- A6 and A8 now share real support locations in [0,1]; A6 separates moment summability from local uniform transform convergence, and A8 states the full scalar Laplace majorant.
- A7 now has the actual polynomial subspace generated by restricted monomials, separate from moment annihilation and the all-tests conclusion.
- A9 and A10 retain the strict separation between general resolvent identities / finite-dimensional Jacobi and their harder trace-class extensions.

Static source readback is recorded in this pass. No Lean/Lake/kernel execution, worker submission, or CI request was performed. No compilation or AX status is claimed.
## Pre-fix round 3 — final

Final third-pass source/API review included an explicit Bochner integral import for A8. A2, A6, A7 and A8 were refined to make analytic domains, variable indexing, support conventions, and measure/functional proof layers explicit.

All ten modules remain registered in the opt-in FoundationalIdentities library. The default target and pinned Lean 4.33.0 / NativeMathlib433 foundation remain unchanged.

Round 3 is complete as static source preparation only. No Lean/Lake/kernel execution, worker submission, CI request, compilation, or AX promotion is claimed.
## Pre-fix round 4 — package integration

Added aggregate source entry `secondgen/FoundationalIdentities.lean`, importing all ten `PreLean.Foundations.*` modules. Registered this aggregate in the opt-in `FoundationalIdentities` Lake library while preserving all ten individual module globs.

Static readback confirms the aggregate module and library registration are present. The default target remains `SecondgenPreLean`; the Lean 4.33.0 pin and NativeMathlib433 dependency are unchanged.

No Lean/Lake/kernel execution, worker submission, or CI request was performed. The aggregate module is an integration seam awaiting native elaboration.
## Queue-failure static preflight correction

A static import audit found that A2 and A8 use `Complex.exp` and should explicitly import `Mathlib.Analysis.SpecialFunctions.ExpDeriv`. This import was added to both modules. This is a source-level preflight correction, not a confirmed diagnosis of a native worker failure.

The existing ten requests remain bound to their original source commit. Do not overwrite or silently rebind them. Before resubmission, inspect the matching local E: diagnostics under slot 01 and distinguish terminal failures from requests that are still active or have no record.

No CI/GitHub polling, Lean/Lake execution, cancellation, or resubmission has been performed as part of this correction.
## Pre-Lean correction round 4 — diagnostics-driven

Native compiler failures were read at exact source lines and corrected at the API boundary. A2, A5, A6, A7, A8, A9 and A10 have new source interfaces addressing the reported errors. A10's determinant and trace maps are now explicit parameters; concrete Matrix adapters remain open.

Static source readback and pinned import-path inspection are complete. No Lean execution was performed by the assistant. The corrected modules require fresh native-worker builds before their source status can be upgraded to build-passed.
## Corrected disjoint resubmission — Round 4

Seven previously failed modules have been resubmitted independently to `leaner-e-01`, all bound to corrected source commit `35b3a72ea9ec99c27d2d38013673e346075756db`. The seven immutable requests were published in one scheduler push (`ef414c8da65ff060d81e1b4275fa5ab9d73b653f`) and individually read back.

At the one post-publication workflow read, GitHub Actions run `50395456317` was queued. Native planner/worker state remains UNKNOWN; no compilation result is claimed.

Round 4 pre-Lean source check is complete. Native revalidation remains pending.
## Pre-Lean round 5 — complete

All ten foundational source modules were statically read back at current branch head `7645a3d38cc8caf4955b37b6b90e19873ecfc517`. Namespace structure and absence of literal proof placeholders were checked; the ten isolated Lake targets and unchanged default target were verified; Lean 4.33.0 pin was verified.

Seven corrected immutable resubmissions (A2, A5–A10) were individually read back from scheduler commit `ef414c8da65ff060d81e1b4275fa5ab9d73b653f`. Every payload binds the same extant source commit, package, exact one-module target, and `leaner-e-01`. They were not duplicated.

A1, A3, A4 retain earlier native exit-zero build evidence, but only the narrow A1 and A4 adapter declarations are treated as closed. A3's mathematical proof obligations remain open. No new native execution result was inspected in this round; corrected resubmissions remain awaiting request-bound worker diagnostics.
## Pre-Lean round 6 — complete

Round 6 re-read all ten source modules and re-applied the seven diagnostics-driven corrections directly to the source files. A2, A5, A6, A7, A8, A9 and A10 are updated. The corrected A7 subtype-topology import and A8 explicit-measure integral interface are now present in source. All relevant imports were checked against the pinned NativeMathlib433 source tree.

All ten isolated Lake targets remain registered; default target and Lean 4.33.0 pin remain unchanged. No literal proof placeholders were found in the ten modules.

Round-6 source commit before this readiness note: `9bf8a79ba4af94a5c704c07d37f9f06eda01fed9`. The seven corrected modules require fresh native builds. Their prior round-4 request payloads point to an older source commit and are superseded by the new round-6 admissions.
## Round 6 — corrected resubmission

Seven modules A2 and A5–A10 were resubmitted independently to `leaner-e-01` against corrected source commit `1c562b8b32d343e5641def31590740714387b17e`. Their immutable request files were published in scheduler commit `cf65bd36c1d9f32a3df41909cfe3e0b8b9129444` and individually read back with exact repository/package/source/target/worker bindings.

Native worker state and compilation outcome are UNKNOWN because no execution-state polling was performed. Prior A1/A3/A4 build evidence remains attached to its original source commit; it is not silently transferred to this new source revision.