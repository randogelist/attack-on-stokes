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

## 2026-12-18 · Ten independent proof checks on E-01

### Earlier native results

Each linked native job recorded an actual module build followed by a matching `finished` event at attempt 1, phase `build`, exit 0, on Leaner slot 01. The source and request links identify the exact scope. The three signs below apply only to these sub-endpoints.

| Scope | Source | Immutable request | Run and native job |
|---|---|---|---|
| !=! A2 Existence and uniqueness for the Bell recurrence | [`b6acf1b3`](https://github.com/randogelist/attack-on-stokes/blob/b6acf1b337fcced4818733cd59ae9d2976f55309/secondgen/PreLean/Foundations/A2BellJets.lean) | [`foundational-a2-bell-existence-20261218-02`](https://github.com/randogelist/test/blob/f86e3f85172fc76ac66b1178884e0278deb5f060/requests/foundational-a2-bell-existence-20261218-02.json) | [50399377408 / 155499331657](https://github.com/randogelist/test/actions/runs/50399377408/job/155499331657) |
| !=! A6 Denominator bound, atomic majorant, moment and transform summability | [`9e29f685`](https://github.com/randogelist/attack-on-stokes/blob/9e29f68535c5883b5bd83b7c00fec3baa833828d/secondgen/PreLean/Foundations/A6AtomicStieltjes.lean) | [`foundational-a6-atomic-9e29f685-e01`](https://github.com/randogelist/test/blob/f86e3f85172fc76ac66b1178884e0278deb5f060/requests/foundational-a6-atomic-9e29f685-e01.json) | [50398804296 / 155497766312](https://github.com/randogelist/test/actions/runs/50398804296/job/155497766312) |
| !=! A7 Span vanishing and the conditional Hausdorff core given polynomial density | [`50cee310`](https://github.com/randogelist/attack-on-stokes/blob/50cee310acce23c10098a279d7f8e7134150091e/secondgen/PreLean/Foundations/A7HausdorffMoments.lean) | [`foundational-a7-hausdorff-core-50cee31-e01`](https://github.com/randogelist/test/blob/f86e3f85172fc76ac66b1178884e0278deb5f060/requests/foundational-a7-hausdorff-core-50cee31-e01.json) | [50398446881 / 155495064028](https://github.com/randogelist/test/actions/runs/50398446881/job/155495064028) |

### Expanded sources and corrected submissions

The [source snapshot](https://github.com/randogelist/attack-on-stokes/tree/df183c570db0438fe6060a8dac97e78e90707d30/secondgen/PreLean/Foundations) contains 30 additional public theorem declarations across ten modules relative to the source files used to prepare this round. All ten source files matched the versions bound to their individual requests. Static checks found all 67 distinct direct Mathlib import paths in the vendored foundation. None of the ten modules imports another foundation target. The `secondgen` package keeps its Lean 4.33.0 toolchain, local NativeMathlib433 dependency and single-module library targets.

The [private scheduler snapshot](https://github.com/randogelist/test/tree/f86e3f85172fc76ac66b1178884e0278deb5f060/requests) contains ten distinct five-field requests listed below. Each binds the research repository, the linked source commit, package `secondgen`, its own `+PreLean.Foundations.<module>:leanArts` target and `leaner-e-01`. Each linked workflow acknowledged the corresponding scheduler commit. The table records the acknowledgement at the time of inspection. No terminal native result for these expanded bindings is asserted here.

| Module | Proof scope | Source | Request | Scheduler observation |
|---|---|---|---|---|
| `A1EulerHomogeneous` | Finite homogeneous decomposition and the graded Euler identity. | [`7d2dca7c`](https://github.com/randogelist/attack-on-stokes/blob/7d2dca7c1cda9dab4f30b1e6893ca4ea2f42555f/secondgen/PreLean/Foundations/A1EulerHomogeneous.lean) | [`foundational-a1-graded-7d2dca7c-e01`](https://github.com/randogelist/test/blob/4b9f86274fa18b2ea47ded04cac24d8af8a7d14d/requests/foundational-a1-graded-7d2dca7c-e01.json) | [QUEUED](https://github.com/randogelist/test/actions/runs/50399586134) |
| `A2BellJets` | All Bell jets for a smooth local logarithm chart, with a concrete evaluation. | [`aece23ab`](https://github.com/randogelist/attack-on-stokes/blob/aece23abf7f3ac039b5aa9f84cf6d5bf989360b7/secondgen/PreLean/Foundations/A2BellJets.lean) | [`foundational-a2-analytic-aece23ab-e01`](https://github.com/randogelist/test/blob/2792b6ababf666e5336eb7a53bf66315fdbf393d/requests/foundational-a2-analytic-aece23ab-e01.json) | [QUEUED](https://github.com/randogelist/test/actions/runs/50400785577) |
| `A3FiniteGramRiesz` | Gram expansion, positive definiteness iff features separate coefficients under strictly positive weights, and the unique Riesz vector. | [`bc248e25`](https://github.com/randogelist/attack-on-stokes/blob/bc248e25b5a78f83e5a322cdcfb0a4ba831d1da7/secondgen/PreLean/Foundations/A3FiniteGramRiesz.lean) | [`foundational-a3-gram-bc248e25-e01`](https://github.com/randogelist/test/blob/08dcbf1e4e117f38b98b48baaa0c5f7e66a2a175/requests/foundational-a3-gram-bc248e25-e01.json) | [QUEUED](https://github.com/randogelist/test/actions/runs/50399821822) |
| `A4DirichletSeriesJets` | Zeta derivatives of all orders and absolute convergence for Re(s) > 1. | [`a4536203`](https://github.com/randogelist/attack-on-stokes/blob/a45362039aa64383ee4456e37dbf0360cae4e3c2/secondgen/PreLean/Foundations/A4DirichletSeriesJets.lean) | [`foundational-a4-zeta-a4536203-e01`](https://github.com/randogelist/test/blob/7561c7cfdb57c421ff4782ab5605d7f209aad855/requests/foundational-a4-zeta-a4536203-e01.json) | [QUEUED](https://github.com/randogelist/test/actions/runs/50399684001) |
| `A5ExponentialLogSeparation` | Distinct real decay and log-degree pairs separate coefficients on any infinite set of natural rows. | [`15ff5808`](https://github.com/randogelist/attack-on-stokes/blob/15ff5808f3245521f42424b8b940f1aaba2f08af/secondgen/PreLean/Foundations/A5ExponentialLogSeparation.lean) | [`foundational-a5-separation-15ff5808-e01`](https://github.com/randogelist/test/blob/baa582cda766fb9d24d4812cd766579448785af8/requests/foundational-a5-separation-15ff5808-e01.json) | [QUEUED](https://github.com/randogelist/test/actions/runs/50400357501) |
| `A6AtomicStieltjes` | Uniform convergence on closed subdisks and the moment series for absolutely summable complex weights. | [`5b39e212`](https://github.com/randogelist/attack-on-stokes/blob/5b39e212479e97c874104caaedf3986c52395d4c/secondgen/PreLean/Foundations/A6AtomicStieltjes.lean) | [`foundational-a6-moments-5b39e212-e01`](https://github.com/randogelist/test/blob/3db7e0f217b391dc8f00f4167848c29f982b6902/requests/foundational-a6-moments-5b39e212-e01.json) | [QUEUED](https://github.com/randogelist/test/actions/runs/50400694232) |
| `A7HausdorffMoments` | Polynomial density and uniqueness of continuous linear functionals on the complex test space over [0,1]. | [`9de4c8e7`](https://github.com/randogelist/attack-on-stokes/blob/9de4c8e7729131ead04d1b446aa026cbe3a7f16d/secondgen/PreLean/Foundations/A7HausdorffMoments.lean) | [`foundational-a7-density-9de4c8e7-e01`](https://github.com/randogelist/test/blob/5c6fbba2859d47d5d1771486833a6c53135a89cc/requests/foundational-a7-density-9de4c8e7-e01.json) | [QUEUED](https://github.com/randogelist/test/actions/runs/50400146451) |
| `A8HeatResolvent` | Countable heat integral on the positive ray with absolutely summable weights and support in [0,1]. | [`26115160`](https://github.com/randogelist/attack-on-stokes/blob/261151609e951f68e585e95921a7d508b74bffe1/secondgen/PreLean/Foundations/A8HeatResolvent.lean) | [`foundational-a8-ray-sign-26115160-e01`](https://github.com/randogelist/test/blob/d938ac2441140e57921eb20d273664a9f338121d/requests/foundational-a8-ray-sign-26115160-e01.json) | [QUEUED](https://github.com/randogelist/test/actions/runs/50401018800) |
| `A9ResolventTraceJets` | Resolvent jets on an open set with two-sided inverses, and pointwise spectral summability given a compact majorant. | [`5a824d45`](https://github.com/randogelist/attack-on-stokes/blob/5a824d45cc5698eb65de66d4823bbb03d476b1db/secondgen/PreLean/Foundations/A9ResolventTraceJets.lean) | [`foundational-a9-jets-5a824d45-e01`](https://github.com/randogelist/test/blob/1375e55e4d1e6446bdf5c27c187256a07fa66e2b/requests/foundational-a9-jets-5a824d45-e01.json) | [QUEUED](https://github.com/randogelist/test/actions/runs/50399508579) |
| `A10FredholmVariation` | Finite Jacobi variation at every invertible real matrix. | [`df183c57`](https://github.com/randogelist/attack-on-stokes/blob/df183c570db0438fe6060a8dac97e78e90707d30/secondgen/PreLean/Foundations/A10FredholmVariation.lean) | [`foundational-a10-diag-df183c57-e01`](https://github.com/randogelist/test/blob/f86e3f85172fc76ac66b1178884e0278deb5f060/requests/foundational-a10-diag-df183c57-e01.json) | [QUEUED](https://github.com/randogelist/test/actions/runs/50401027183) |

### Diagnostics behind the corrections

- A9 had a [rewrite failure](https://github.com/randogelist/test/actions/runs/50398561479/job/155495172516) when distribution expanded the inner differences. Factoring the common products first preserves the difference of the two resolvent parameters.
- A8 had an [unresolved inverse sign](https://github.com/randogelist/test/actions/runs/50399081962/job/155498540349). The revised scalar integral cancels numerator and denominator signs before rewriting to the inverse. The new request supersedes [`foundational-a8-countable-f7d44dbb-e01`](https://github.com/randogelist/test/blob/0016281756c3cdaa9a17472eee328d083bf0c5f1/requests/foundational-a8-countable-f7d44dbb-e01.json) for this check.
- A10 had an [unevaluated identity product](https://github.com/randogelist/test/actions/runs/50399165718/job/155499232143). The revised calculation evaluates each diagonal factor at zero explicitly. The new request supersedes [`foundational-a10-invertible-bc913331-e01`](https://github.com/randogelist/test/blob/ba2c551d72812d093f61db819795321958cee4d7/requests/foundational-a10-invertible-bc913331-e01.json) for this check.

The earlier requests remain immutable. Each future result must be matched to its own source, target, request, worker, run and attempt. In particular A7 concerns continuous linear functionals. Identification of complex measures, the operator trace-class specialization in A9 and the infinite-dimensional Fredholm extension in A10 remain separate obligations. These submissions make no claim of PNT-DAI admission, OZDI, final certification, database admission or binary publication.
