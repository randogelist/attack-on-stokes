# Strong_measureman theorem register

**Checkpoint_Major_Major · B-Tier · fixed viscosity and one fixed Gaussian law per domain**

[Closure plan and helper assignments](T3_STRONG_MEASUREMAN_PLAN.md) · [Full derivation](../B-Tier-Major-Major/Strong_measureman.txt) · [Machine-readable register](STRONG_MEASUREMAN_THEOREMS.json) · [Project frontier](MAIN_FRONTIER.json)

**SM-T09 remains open.** For the selected torus model, SM-T09 now holds if and only if the fixed-law native budget tail in SM-T08 tends to zero. The global trace image equals ordinary regularity of the original smooth field. The probability of failure is exactly the limiting mass above a growing budget. [Registered torus equivalence](../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean)

**SM-IFF** is the cross-domain priority. Each arrow assumes its source endpoint as a logical premise. Proving both arrows gives the equivalence. To establish probability one by transfer, first prove one endpoint independently. The other then follows from the outgoing arrow. SM04 is a consequence only.

## Interpretation

T and R denote the unit three-torus and Euclidean three-space. Use the same positive viscosity throughout. Each Gaussian covariance is fixed before taking limits. Let $A$ and $A_m$ be the admitted trace sets globally and through integer horizon $m$, respectively. Write $\delta=\mu(A^c)$ and $p_D(H,K)=\limsup_n\mu_D(B_{D,n}(H)>K)$. The periodic QFB window is $\tau_Q=\|a\|_2^4/(8\pi^2\nu^5)$. It shortens the physical budget test only.

The IDs below are supplementary research identifiers. The Lean-checked entries have source and declaration names in the machine-readable register. Section numbers refer to the full derivation. A plus sign means all listed inputs are used. “Or” separates alternative routes. For an open input, dependencies give the context for its proof.

- **Lean checked** — The indicated statement and its explicit hypotheses pass Lean 4.33.0.
- **conditional** — B-Tier implication derived under the listed hypotheses.
- **native bridge** — Domain realization required. Existing inputs or source candidates cover only part of the statement.
- **open input** — Open analytical or measurability obligation.
- **open goal** — Open conclusion. The listed dependencies describe sufficient routes.

## Shared probability and GGH lemmas

| ID | Theorem and statement | Status | Dependencies |
|---|---|---|---|
| SM01 | `STRONG_MEASUREMAN_3D_FAILURE_SPLIT` · §2<br>For measurable A ⊆ Reg, δ = μ(S ∖ A) = μ(T\* < ∞) + μ(Reg ∖ A). Strong holds iff both terms vanish. Assume Reg = {T\* = ∞}. | conditional | — |
| SM02 | `STRONG_MEASUREMAN_3D_ACTION_TAIL_IDENTITY` · §5<br>For finite H, lim_{K→∞} limsup_n μ(B_n(H) > K) = μ(T\* ≤ H). Require measurable finite cutoff actions, boundedness before T\* and eventual escape at or after it. | conditional | — |
| SM03 | `STRONG_MEASUREMAN_3D_FROM_GGH_WINDOWS` · §9<br>With measurable sound quotient readout, trace-preserving restriction and native realization of compatible families, A = ⋂_m A_m. Strong iff every A_m has full measure. Reg ∖ A = ⋃_m (Reg ∖ A_m). | Lean checked | — |
| SM04 | `STRONG_MEASUREMAN_3D_SPARSE_EXCEPTIONS` · §7<br>Assume Strong and full support. Breakdown is null. If T\* is lower semicontinuous, each {T\* ≤ m} is closed nowhere dense and their union is meagre. If Reg is open, the union itself is closed nowhere dense. Existence is undecided. | conditional | SM01 |

## Periodic first target

SM-T01 and SM-T03 through SM-T07 were verified together at `6f0c6446ded9a8ba72bb9e4fa484101e640c6452`. Lean 4.33.0 completed the 9,173-job build. A separate import checked 44 distinct registered and supporting declarations, together with the original sampler-to-field admission mass identity. The audit reported only `propext`, `Classical.choice` and `Quot.sound`. The command and source mappings are in the [machine-readable register](STRONG_MEASUREMAN_THEOREMS.json).

The selected torus witness type is `PhysicalFamily.Global`. Its finite witnesses use strict M7 charts centered at an exact physical solution with zero correction and an ordinary front extending past the closed window. The global witness carries compatible equal-trace classes and the ordinary trajectory at that same trace. [Physical family](../B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean)

| ID | Theorem and statement | Status | Dependencies |
|---|---|---|---|
| SM-T01 | `T3_FIXED_LAW_AND_MEASURABILITY` · §1<br>The fixed centered Gaussian on smooth periodic mean-zero solenoidal fields is nondegenerate and has full support. The maximal lifetime, native cutoff actions at the original QFB time and selected finite and global trace events are measurable. | Lean checked | — |
| SM-T02 | `T3_NATIVE_ACTION_DICHOTOMY` · §3<br>For every datum, Reg iff T\* = ∞. Every finite cutoff action is finite. For H < T\* the sequence is bounded. For H ≥ T\* it eventually exceeds every finite threshold. Use spherical n+1 and prove the strict QFB restart τ_Q < T\* ⇒ T\* = ∞. | Lean checked | — |
| SM-T03 | `T3_GGH_TRACE_SOUNDNESS` · §9<br>Each selected strict M7 witness carries its physical front, exact center and original readout. Equal traces identify quotient classes, and their velocities and mean-zero pressures agree on the overlap. Every global trace is ordinarily regular. | Lean checked | — |
| SM-T04 | `T3_GGH_HORIZON_RESTRICTION` · §9<br>Restricting a selected window class preserves the original readout and physical trajectory. Restrictions compose, and the normalized forcing agrees on the shorter slab. | Lean checked | SM-T03 |
| SM-T05 | `T3_GGH_GLOBAL_REALIZATION` · §9<br>Every compatible family of equal-readout classes has a global representative with its glued ordinary trajectory and initial trace. Its half-line coordinate agrees with every selected center, and the global trace image is the intersection of the window images. | Lean checked | SM-T03 + SM-T04 |
| SM-T06 | `T3_GGH_WINDOW_NULL_GAP` · §9<br>For each integer m ≥ 1, every globally regular datum is admitted on window m in the selected model. The fixed field law assigns zero mass to Reg ∖ A_m. | Lean checked | SM-T01 + SM-T02 + SM-T03 |
| SM-T07 | `T3_GGH_ALMOST_SURE_LIFT` · §9<br>The selected global trace event equals ordinary regularity of the original field. The fixed field law assigns zero mass to Reg ∖ A. | Lean checked | SM03 + SM-T01 + SM-T03 + SM-T04 + SM-T05 + SM-T06 |
| SM-T08 | `T3_FIXED_LAW_BUDGET_COVERAGE` · §3<br>K_T = sup_n B_{T,n}(a,τ_Q(a,ν)). Prove lim_{M→∞} μ_T(K_T > M) = 0. | open input | SM-T01 + SM-T02 |
| SM-T09 | `T3_STRONG_MEASUREMAN` · §3<br>μ_T(A_T) = 1. The listed route is independent of the other domain. It permits a nonempty null exceptional set. | open goal | SM01 + SM-T01 + SM-T02 + SM-T03 + SM-T07 + SM-T08 **or** SM-T10 + SM-T07 + SM-T08 **or** SM-T08 |
| SM-T10 | `T3_STRONG_MEASUREMAN_FINITE_SECTION_IDENTITY` · §3<br>For S_M = {K_T ≤ M}, δ_T = lim_M μ_T(K_T > M) + lim_M μ_T(S_M ∖ A_T). Strong_T iff for every ε > 0 some finite M gives μ_T(S_M ∩ A_T) ≥ 1−ε. | Lean checked | SM01 + SM-T01 + SM-T02 + SM-T03 |

## Whole-space companion

| ID | Theorem and statement | Status | Dependencies |
|---|---|---|---|
| SM-R01 | `R3_FIXED_LAW_AND_MEASURABILITY` · §1<br>Specify one centered nondegenerate full-support Gaussian on solenoidal Schwartz data. Prove measurability of T\*, cutoff actions, and admitted trace images for its completion. | open input | — |
| SM-R02 | `R3_NATIVE_ACTION_DICHOTOMY` · §4<br>For every datum, Reg iff T\* = ∞. Every finite cutoff action is finite. For H < T\* the sequence is bounded. For H ≥ T\* it eventually exceeds every finite threshold. Use the native Friedrichs family on every integer horizon. Supply WholeSpaceInputs. | native bridge | — |
| SM-R03 | `R3_GGH_TRACE_SOUNDNESS` · §9<br>Global and finite-horizon admitted classes give exact regular trajectories with original trace, unique on overlap in the native pressure gauge. Equal traces identify quotient classes. Exclude retraction to a different seed. | native bridge | — |
| SM-R04 | `R3_GGH_HORIZON_RESTRICTION` · §9<br>For n ≥ m, the admitted quotient class at n restricts to an admitted class at m with the same trace and restricted trajectory. Restrictions compose. | native bridge | SM-R03 |
| SM-R05 | `R3_GGH_GLOBAL_REALIZATION` · §9<br>Native global classes restrict to every window. Conversely each compatible family of quotient classes has a native global representative with its trace. Check any additional global norm or admission threshold. | native bridge | SM-R03 + SM-R04 |
| SM-R06 | `R3_GGH_WINDOW_NULL_GAP` · §9<br>For each integer m ≥ 1, μ(Reg ∖ A_m) = 0. Only globally regular data are tested. No universal admission of all data through m is assumed. | open input | SM-R01 + SM-R02 + SM-R03 |
| SM-R07 | `R3_GGH_ALMOST_SURE_LIFT` · §9<br>μ(Reg ∖ A) = 0. Sufficient route via the countable window gaps and global realization. A direct proof of this global null-gap statement can replace that route. | open goal | SM03 + SM-R01 + SM-R03 + SM-R04 + SM-R05 + SM-R06 |
| SM-R08 | `R3_FIXED_LAW_BUDGET_COVERAGE` · §4<br>For each integer H ≥ 1, prove lim_{M→∞} μ_R(sup_n B_{R,n}(a,H) > M) = 0. Thresholds may depend on H. | open input | SM-R01 + SM-R02 |
| SM-R09 | `R3_STRONG_MEASUREMAN` · §4<br>μ_R(A_R) = 1. The listed route is independent of the other domain. It permits a nonempty null exceptional set. | open goal | SM01 + SM-R01 + SM-R02 + SM-R03 + SM-R07 + SM-R08 |

## Directed transfers and equivalence

| ID | Theorem and statement | Status | Dependencies |
|---|---|---|---|
| SM-RT1 | `R3_TO_T3_FIXED_LAW_TAIL_COMPARISON` · §§5–6<br>For every target H and ε > 0, choose source h, finite c ≥ 0 and finite F(K) → ∞ such that p_T(H,F(K)) ≤ ε + c p_R(h,K) for all large K. Choose c,h independently of K. | open input | SM-T01 + SM-R01 + SM-T02 + SM-R02 |
| SM-RT2 | `R3_TO_T3_STRONG_MEASUREMAN` · §5<br>Assuming Strong_R, conclude Strong_T from the directed estimate and the target almost-sure lift. Source Strong is a logical premise. | conditional | SM01 + SM02 + SM-RT1 + SM-R03 + SM-T03 + SM-T07 |
| SM-TR1 | `T3_TO_R3_FIXED_LAW_TAIL_COMPARISON` · §§5–6<br>For every target H and ε > 0, choose source h, finite c ≥ 0 and finite F(K) → ∞ such that p_R(H,F(K)) ≤ ε + c p_T(h,K) for all large K. Choose c,h independently of K. | open input | SM-T01 + SM-R01 + SM-T02 + SM-R02 |
| SM-TR2 | `T3_TO_R3_STRONG_MEASUREMAN` · §5<br>Assuming Strong_T, conclude Strong_R from the directed estimate and the target almost-sure lift. Source Strong is a logical premise. | conditional | SM01 + SM02 + SM-TR1 + SM-T03 + SM-R03 + SM-R07 |
| SM-IFF | `T3_STRONG_MEASUREMAN_IFF_R3_STRONG_MEASUREMAN` · §§2,5<br>Strong_T ⇔ Strong_R at fixed ν and fixed Gaussian pair. Equivalently δ_T > 0 ⇔ δ_R > 0. Prove both directional implications with their inputs discharged, or prove both endpoints independently. | open goal | SM-TR2 + SM-RT2 **or** SM-T09 + SM-R09 |

## Existing project support

- **SM-T01.** The field law has variance `exp(−2|k|²)` in each real Fourier coordinate. It has full support in the smooth topology and positive variance on every nonzero continuous linear observation. The native action at the original field’s QFB time and the maximal lifetime are measurable. A closed window is admitted precisely when the lifetime is strictly greater than its endpoint. The finite and global admission events are Borel. [Fixed Gaussian](../B-Tier-Major-Major/StrongMeasuremanFixedLaw.lean) · [Full support](../B-Tier-Major-Major/StrongMeasuremanFullSupport.lean) · [Lifetime](../B-Tier-Major-Major/StrongMeasuremanFixedTrace.lean) · [Window events](../B-Tier-Major-Major/StrongMeasuremanPhysicalWindowLaw.lean) · [Global event](../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean)
- **SM-T03–05.** `PhysicalFamily.ofFront` constructs the strict representative and recovers its original readout. Shortening preserves the physical trajectory and its normalized forcing. `PhysicalFamily.realization` builds the global witness from the compatible classes, and `coordinate_matches_center` identifies its half-line Stokes coordinate on every window. [Exact references and realization](../B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean) · [Overlap](../B-Tier-Major-Major/StrongMeasuremanPhysicalSelection.lean) · [Trace quotient and restrictions](../B-Tier-Major-Major/StrongMeasuremanWindows.lean)
- **SM-T06–07.** `PhysicalFamily.exists_of_orbit` gives every ordinarily regular datum a global representative with its own velocity, pressure and trace. The registered theorems `T3_GGH_WINDOW_NULL_GAP` and `T3_GGH_ALMOST_SURE_LIFT` give zero mass for the corresponding finite and global gaps. [Original-trace orbit](../B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean) · [Fixed-law null gaps](../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean)
- **SM-T08.** For every positive viscosity and every positive threshold, the fixed Gaussian assigns positive probability to ordinarily regular draws whose supremum of native cutoff actions is below that threshold. The remaining estimate is that the probability *above* a growing threshold tends to zero. [Positive budget sector](../B-Tier-Major-Major/StrongMeasuremanGaussianSmallSector.lean) · [Conditional finite-certificate estimates](../B-Tier-Major-Major/T3_ConditionalCertificateMass.txt)
- SM-T02 is proved for the canonical spherical Galerkin family and its datum-dependent QFB horizon. [Native action dichotomy](../PriorityBase/CanonicalIdentities/XRegular/StrongMeasuremanBudget.lean)
- SM-T10 and SM03 have opt-in native builds. Their hypotheses are explicit. [Finite sections](../B-Tier-Major-Major/StrongMeasuremanFiniteSections.lean) · [Window realization](../B-Tier-Major-Major/StrongMeasuremanWindows.lean)
- [AllDimensions](../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/AllDimensions.lean) states the whole-space inputs for SM-R02. The datum class is Schwartz.
- [GGH M1–M5](../docs/UNFORCED.md) provides the intended readout and trajectory interfaces. The local tangent Lie algebra and a transported Hilbert metric do not prove probability-one admission.
- [D1-TRANSFER](subspines/D1-TRANSFER.md) concerns universal obstruction transfer. [measureman_B](../B-Tier-Mejor/measureman_B.txt) varies the law. Neither supplies the fixed-law directional estimates.
