# Foundational A-Tier CI repair log

Branch: main
Package: secondgen
Toolchain: Lean 4.33.0 / NativeMathlib433
Worker route: Leaner E workers through randogelist/test

## Native evidence from the first disjoint test round

| Request | Native target | Native build result | Overall workflow |
|---|---|---:|---|
| foundational-a1-20261218-02 | PreLean.Foundations.A1EulerHomogeneous | exit 0 | success |
| foundational-a2-20261218-02 | PreLean.Foundations.A2BellJets | exit 1 | failure |
| foundational-a3-20261218-02 | PreLean.Foundations.A3FiniteGramRiesz | exit 0 | cache-inventory follow-up failed |
| foundational-a4-20261218-02 | PreLean.Foundations.A4DirichletSeriesJets | exit 0 | cache-inventory follow-up failed |
| foundational-a5-20261218-02 | PreLean.Foundations.A5ExponentialLogSeparation | exit 1 | failure |
| foundational-a6-20261218-02 | PreLean.Foundations.A6AtomicStieltjes | exit 1 | failure |
| foundational-a7-20261218-02 | PreLean.Foundations.A7HausdorffMoments | exit 1 | failure |
| foundational-a8-20261218-02 | PreLean.Foundations.A8HeatResolvent | exit 1 | failure |
| foundational-a9-20261218-02 | PreLean.Foundations.A9ResolventTraceJets | exit 1 | failure |
| foundational-a10-20261218-02 | PreLean.Foundations.A10FredholmVariation | exit 1 | failure |

Native build results are taken from request-bound `LEANER_TEST finished` events and job conclusions. A successful build is distinct from the overall workflow result; cache inventory notification is post-build and does not invalidate a zero compiler exit.

## Source repairs made

- A2: imported the pinned MvPolynomial evaluation API needed for `eval₂`.
- A5: replaced unsupported real exponent notation `x ^ y` with `Real.rpow` and imported `Mathlib.Analysis.SpecialFunctions.Pow.Real`.
- A6: changed the `tsum` binder to explicit `∑' n : ℕ, ...`; imported `Mathlib.Analysis.Complex.Basic` for the complex topology/normed structure used by the countable kernel.
- A7: added the real and complex topology instances. Static source inspection then found that `Mathlib.Topology.Instances.Real` is not a module in the pinned foundation; corrected it to `Mathlib.Topology.Instances.RealVectorSpace`.
- A8: imported `Mathlib.MeasureTheory.Measure.Lebesgue.Basic` to provide the Lebesgue measure-space instance on ℝ; retained the Bochner integral import.
- A9: added `[NormedRing A]` to supply the seminormed-ring structure required by the normed algebra API, and renamed the binder `λ` to `eigenvalue` because `λ` is reserved syntax.
- A10: imported `Mathlib.LinearAlgebra.Matrix.Determinant.Basic` and `Mathlib.LinearAlgebra.Matrix.Trace`; replaced the malformed trailing doc-comment with a normal block comment.
- Aggregate `FoundationalIdentities.lean`: imports were moved to the file header before the module documentation command.

## Queue / scheduler recovery

Corrected-source retry requests were published with new immutable IDs. The scheduler planning jobs for these retry pushes failed before any build job was dispatched: the GitHub job records had no runner name and no step records, and the job-log endpoint returned BlobNotFound. This is not sufficient evidence to classify the failure as a request-schema error or a Lean compiler error.

GitHub's rerun-failed-jobs action was successfully requested for the affected failed planning runs. A rerun acknowledgement does not establish that the planner or native worker started. No post-rerun execution state is asserted in this file.

## Closed Lean-verified sub-endpoints

1. `Secondgen.Foundations.A1.euler_homogeneous`: native Leaner build exit 0 on request `foundational-a1-20261218-02`, source commit `9cdc8e2d473ccf6e26b83f6dd3610ca21eee8faf`. This is the homogeneous Euler adapter only. The general graded decomposition target remains open.
2. `Secondgen.Foundations.A4.lseries_iteratedDeriv`: native Leaner build exit 0 on request `foundational-a4-20261218-02`, same source commit. This is the generic L-series derivative adapter only. The constant-one zeta coefficient specialization remains open.

These two narrow sub-endpoints have kernel-checked compiled declarations via successful Lean builds. They do not close the full A1/A4 identity programs.

## Still open

- A2 Bell recurrence construction, uniqueness and analytic jet theorem.
- A3 Gram expansion, strict positivity and finite Riesz solve. The source module builds, but these proof obligations are not yet proved.
- A4 constant-one coefficient identity and zeta specialization.
- A5 finite exponential-log separation proof.
- A6 denominator estimate, local-uniform convergence and moment expansion.
- A7 polynomial density and finite-complex-measure uniqueness adapter.
- A8 scalar Laplace integral and Fubini extension.
- A9 resolvent derivative hierarchy and trace-class specialization.
- A10 finite-dimensional Jacobi proof; trace-class Fredholm extension remains a separate library gap.

## Evidence limits

- Source repairs are published on main.
- A1/A3/A4 successful native builds are supported by exact request-bound logs.
- A3/A4 cache inventory follow-up failures are not compiler failures.
- Retry publication and rerun acknowledgements do not establish QUEUED, RUNNING or FINISHED states.
- No further CI polling was performed after requesting the failed-job reruns.
- No A-Tier promotion is claimed for any full identity.
- `!=!` applies only to the two narrow compiled adapter endpoints listed above, not to the full A1/A4 packages.
## Follow-up after the repair-log publication

Current source branch was re-read at commit `61b6c484444b55206b75f9398ee84162f28e5d68`. The repaired A2 import, A5 `Real.rpow`, A6 explicit `tsum` binder/complex import, A7 `RealVectorSpace` topology import, A8 Lebesgue measure import, A9 `NormedRing` assumptions, and A10 determinant/trace imports are present in the current source tree.

A2's first native failure was specifically `Unknown constant MvPolynomial.eval₂`; the correction added `Mathlib.Algebra.MvPolynomial.Eval`. The retry that contains this correction has not reached native compilation because its scheduler planning job failed before dispatch.

The failed planning job for run `50393240711` was retried through the GitHub failed-job rerun action. Attempt 3 again ended in failure with no runner assignment and no recorded steps; its job log endpoint returned `BlobNotFound`. This establishes a scheduler/hosted-planner obstruction, but does not identify its internal cause. No further reruns were issued.

Current distinction:

- Native build pass: A1, A3, A4 at source commit `9cdc8e2d473ccf6e26b83f6dd3610ca21eee8faf`.
- Full theorem closure: only the direct A1 homogeneous adapter and direct A4 generic L-series derivative adapter are closed at the narrow declaration level; A3's source build contains interfaces/definitions, not the Gram proof.
- Corrected source present but native retest blocked: A2, A5, A6, A7, A8, A9, A10.
- Aggregate import syntax corrected in source; aggregate build not verified.

Queue recovery is blocked until the private Test planner job can be assigned a runner and emit diagnostics. Do not equate its GitHub run failure with a Lean compiler failure.
## Pre-Lean correction round 4 — exact native diagnostics addressed

Compiler diagnostics were retrieved for the original failed disjoint builds:

- A2: `Unknown constant MvPolynomial.eval₂`.
- A5: failed synthesis of `HPow ℝ ℝ` at the real decay power.
- A6: parser failure at the typed `∑'` binder, cascading invalid field notation, and missing `TopologicalSpace ℂ`.
- A7: missing `TopologicalSpace (↑(Set.Icc 0 1))`.
- A8: missing `MeasureTheory.MeasureSpace ℝ`.
- A9: missing `SeminormedRing A` and the reserved token `λ`.
- A10: unresolved `Matrix.det` and `Matrix.trace` in the imported pinned environment, followed by a parser cascade at the end of the module.

Current source corrections:

- A2 now uses a `JetEvaluation` structure carrying a ring hom and its generator-value contract; no unresolved `eval₂` constant is referenced.
- A5 now defines the positive-base decay as `Real.exp (-α * Real.log n)`.
- A6 uses `tsum (fun n => ...)` and imports `Mathlib.Topology.Instances.Complex`.
- A7 imports `Mathlib.Topology.Algebra.Ring.Real` and `Mathlib.Topology.Basic` in addition to the continuous-map API.
- A8 imports `Mathlib.Topology.Algebra.Ring.Real`, `Mathlib.MeasureTheory.Topology`, and `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic` to establish the measure/topology context.
- A9 now explicitly assumes `[SeminormedRing A] [NormedAlgebra ℂ A]` and uses the already corrected `eigenvalue` identifier.
- A10's core contract now accepts determinant and trace maps as parameters; concrete Matrix adapters are explicitly separated rather than referring to unresolved constants.

All seven corrected modules are source-published. Their fresh native builds have not yet been run. A1, A3, and A4 retain their earlier exact native exit-0 evidence at the older source revision; no full theorem promotion is inferred from those builds.
## Corrected disjoint resubmission — Round 4

Corrected source commit: `35b3a72ea9ec99c27d2d38013673e346075756db`.
Scheduler repository: `randogelist/test`, branch `main`.
Admission commit: `ef414c8da65ff060d81e1b4275fa5ab9d73b653f`.
Worker binding: `leaner-e-01` for each request.

Seven corrected, disjoint request files were published in one push and individually read back:

| Request ID | Exact target |
|---|---|
| `foundational-a2-20261218-04` | `+PreLean.Foundations.A2BellJets:leanArts` |
| `foundational-a5-20261218-04` | `+PreLean.Foundations.A5ExponentialLogSeparation:leanArts` |
| `foundational-a6-20261218-04` | `+PreLean.Foundations.A6AtomicStieltjes:leanArts` |
| `foundational-a7-20261218-04` | `+PreLean.Foundations.A7HausdorffMoments:leanArts` |
| `foundational-a8-20261218-04` | `+PreLean.Foundations.A8HeatResolvent:leanArts` |
| `foundational-a9-20261218-04` | `+PreLean.Foundations.A9ResolventTraceJets:leanArts` |
| `foundational-a10-20261218-04` | `+PreLean.Foundations.A10FredholmVariation:leanArts` |

GitHub Actions created workflow run `50395456317` for admission commit `ef414c8da65ff060d81e1b4275fa5ab9d73b653f`; at the single post-publication read it was `queued`. This is the hosted workflow state only. It does not prove that the private planner started or that any native worker request reached QUEUED/RUNNING.

All seven request payloads were read back with exact repository, source commit, package, target, and worker bindings. No native compiler result is yet available for Round 4.
## Pre-Lean round 5 — post-correction audit and admission readback

Audited the current ten source modules on `main` at source-tree head `7645a3d38cc8caf4955b37b6b90e19873ecfc517`. All ten module files were read back; each has one expected namespace, a closing namespace declaration, and no literal `sorry`, `admit`, or `axiom` command. The ten individual Lake targets remain registered and `defaultTargets = [SecondgenPreLean]` is unchanged. The package toolchain remains `leanprover/lean4:v4.33.0`.

Seven corrected request payloads were independently read back from scheduler commit `ef414c8da65ff060d81e1b4275fa5ab9d73b653f`: A2 and A5–A10. All seven have exactly the intended repository (`randogelist/attack-on-stokes`), package (`secondgen`), source commit (`35b3a72ea9ec99c27d2d38013673e346075756db`), one-module target, and worker (`leaner-e-01`). The source commit exists. These requests are the current corrected resubmissions; no duplicate requests were created in this audit.

Round 5 static review findings:

- A2 now avoids the incorrectly referenced `MvPolynomial.eval₂` constant and uses a ring-hom evaluation interface with an explicit generator law. This is a source contract, not yet the Bell identity proof.
- A5 now represents the positive-base decay using `Real.exp (-α * Real.log n)`; the asymptotic separation theorem remains unproved.
- A6 uses `tsum (fun n => ...)` and imports the complex topology instance; convergence bounds and the Stieltjes expansion remain unproved.
- A7 imports the real topological-ring, topology basics, and complex topology modules before defining `C(Set.Icc 0 1, ℂ)`. Stone–Weierstrass and measure uniqueness remain unproved.
- A8 imports the real topological-ring, Lebesgue measure, measure topology, and interval-integral modules. The scalar Laplace identity and Fubini theorem remain unproved.
- A9 uses `[SeminormedRing A] [NormedAlgebra ℂ A]`, matching the class prerequisites identified in the pinned Mathlib source. The resolvent derivative hierarchy remains unproved.
- A10 no longer names unresolved `Matrix.det` or `Matrix.trace` declarations in the core contract; it parameterizes determinant and trace maps. The concrete Matrix adapters and Jacobi proof remain open.

Submission decision: A2 and A5–A10 are already resubmitted with immutable request IDs, so no duplicate retry was emitted. A1, A3, and A4 retain their prior successful native build receipts; their sources are unchanged in the corrected source revision.

No CI/GitHub execution state was polled during this round. The existing corrected request set has publication/readback evidence only; native execution results for the corrected source remain UNKNOWN.
## Pre-Lean round 6 — re-read, repair, and corrected resubmission

Current source head before the final round-6 documentation update: `9bf8a79ba4af94a5c704c07d37f9f06eda01fed9`.

Static audit re-read all ten individual modules, confirmed their closing namespace declarations, found no literal `sorry`, `admit`, or `axiom` commands, confirmed all ten isolated Lake targets, preserved `defaultTargets = [SecondgenPreLean]`, and confirmed Lean 4.33.0.

Round-6 actual source changes:

- A2: uses the explicit `JetEvaluation` ring-hom contract rather than the unresolved `MvPolynomial.eval₂` constant.
- A5: uses `Real.exp (-α * Real.log n)` rather than the unsupported `HPow ℝ ℝ` expression.
- A6: uses `tsum (fun n : ℕ => ...)` and imports the complex topology instance.
- A7: imports `Mathlib.Topology.Constructions` to provide the subtype topology needed for continuous maps on `[0,1]`.
- A8: changes the scalar Laplace integral to accept an explicit `Measure ℝ` parameter and integrates against its restriction to `(0,∞)`. This avoids requiring a global implicit `MeasureSpace ℝ` merely to elaborate the contract; the intended volume specialization remains a separate theorem.
- A9: explicitly assumes `[SeminormedRing A] [NormedAlgebra ℂ A]`.
- A10: uses determinant and trace maps as explicit parameters, leaving concrete Matrix adapters as a separate proof obligation.

All new import paths were checked to exist in the pinned NativeMathlib433 source tree: Topology.Constructions, Topology.Algebra.Ring.Real, Topology.Instances.Complex, MeasureTheory.Measure.Lebesgue.Basic, MeasureTheory.Integral.Bochner.Basic, Analysis.SpecialFunctions.Exp, and Analysis.Normed.Algebra.Basic.

These are static source repairs only. No local Lean execution or kernel audit was performed. Fresh native builds are required.
## Round 6 disjoint resubmission receipt

Corrected source commit: `1c562b8b32d343e5641def31590740714387b17e`.
Scheduler repository: `randogelist/test`, branch `main`.
Admission commit: `cf65bd36c1d9f32a3df41909cfe3e0b8b9129444`.
Worker: `leaner-e-01`.

Seven fresh immutable disjoint requests were published in one scheduler push and individually read back with exact bindings:

| Request ID | Target |
|---|---|
| `foundational-a2-20261218-05` | `+PreLean.Foundations.A2BellJets:leanArts` |
| `foundational-a5-20261218-05` | `+PreLean.Foundations.A5ExponentialLogSeparation:leanArts` |
| `foundational-a6-20261218-05` | `+PreLean.Foundations.A6AtomicStieltjes:leanArts` |
| `foundational-a7-20261218-05` | `+PreLean.Foundations.A7HausdorffMoments:leanArts` |
| `foundational-a8-20261218-05` | `+PreLean.Foundations.A8HeatResolvent:leanArts` |
| `foundational-a9-20261218-05` | `+PreLean.Foundations.A9ResolventTraceJets:leanArts` |
| `foundational-a10-20261218-05` | `+PreLean.Foundations.A10FredholmVariation:leanArts` |

All seven requests bind to source commit `1c562b8b32d343e5641def31590740714387b17e`, package `secondgen`, and worker `leaner-e-01`. The exact request payloads were read back successfully. No CI/GitHub execution-state polling was performed; native worker states and compiler outcomes remain UNKNOWN.
## CI route correction — planner moved onto assigned native E worker

The scheduler workflow's `plan` job previously used `runs-on: ubuntu-latest`. The observed planner failures had no runner assignment and no executed steps. Although the available records did not prove the internal GitHub cause, retaining a hosted-runner dependency was unnecessary for this native-only workflow. The planner performs Python request validation and selection only; it does not execute Lean, Lake, or kernel audits.

Changed `randogelist/test/.github/workflows/unified-leaner.yml` so the planner runs on `[leaner-e, leaner-e-01]`. This removes the hosted Ubuntu runner dependency and puts the planner on the explicitly assigned E-backed worker. The subsequent seven native build jobs also target slot 01 and therefore execute serially on the same assigned worker after the planner releases it. No worker service, cache, toolchain, dependency pin, or fallback was changed.

One atomic scheduler push updated the workflow and added seven fresh immutable requests:

- Scheduler commit: `f8970d069e8a05912ba36b400f3df1e84b6aeeed`.
- Source commit: `1c562b8b32d343e5641def31590740714387b17e`.
- Worker: `leaner-e-01`.
- Requests: `foundational-a2-20261218-06` and `foundational-a5-20261218-06` through `foundational-a10-20261218-06`.

Each request payload and the updated workflow line were read back from the exact scheduler commit. All seven payloads match repository, source commit, package, one-module target, and worker. This establishes publication and source readback only. No CI/GitHub state polling was performed, so no planner start, worker queue, build start, or compiler result is claimed.