# Strong_measureman theorem register

**Checkpoint_Major_Major · B-Tier · fixed viscosity and one fixed Gaussian law per domain**

[Closure plan and helper assignments](T3_STRONG_MEASUREMAN_PLAN.md) · [Full derivation](../B-Tier-Major-Major/Strong_measureman.txt) · [Machine-readable register](STRONG_MEASUREMAN_THEOREMS.json) · [Project frontier](MAIN_FRONTIER.json)

**SM-T09 remains open.** SM-T02 identifies global ordinary regularity with finite native torus action. SM-T10 gives the finite-section probability identity. Both pass Lean, as does SM03 under its window realization hypotheses. To conclude SM-T09 for the specified law, prove SM-T08's tightness estimate and SM-T07's global admission gap, with the original trace and measurable events. [Checked conditional reduction](../B-Tier-Major-Major/StrongMeasuremanTorus.lean)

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

| ID | Theorem and statement | Status | Dependencies |
|---|---|---|---|
| SM-T01 | `T3_FIXED_LAW_AND_MEASURABILITY` · §1<br>Specify one centered nondegenerate full-support Gaussian on smooth periodic solenoidal zero-mean data. Prove measurability of T\*, cutoff actions including the random QFB horizon, and admitted trace images for its completion. | open input | — |
| SM-T02 | `T3_NATIVE_ACTION_DICHOTOMY` · §3<br>For every datum, Reg iff T\* = ∞. Every finite cutoff action is finite. For H < T\* the sequence is bounded. For H ≥ T\* it eventually exceeds every finite threshold. Use spherical n+1 and prove the strict QFB restart τ_Q < T\* ⇒ T\* = ∞. | Lean checked | — |
| SM-T03 | `T3_GGH_TRACE_SOUNDNESS` · §9<br>Global and finite-horizon admitted classes give exact regular trajectories with original trace, unique on overlap in the native pressure gauge. Equal traces identify quotient classes. Exclude retraction to a different seed. | native bridge | — |
| SM-T04 | `T3_GGH_HORIZON_RESTRICTION` · §9<br>For n ≥ m, the admitted quotient class at n restricts to an admitted class at m with the same trace and restricted trajectory. Restrictions compose. | native bridge | SM-T03 |
| SM-T05 | `T3_GGH_GLOBAL_REALIZATION` · §9<br>Native global classes restrict to every window. Conversely each compatible family of quotient classes has a native global representative with its trace. Check any additional global norm or admission threshold. | native bridge | SM-T03 + SM-T04 |
| SM-T06 | `T3_GGH_WINDOW_NULL_GAP` · §9<br>For each integer m ≥ 1, μ(Reg ∖ A_m) = 0. Only globally regular data are tested. No universal admission of all data through m is assumed. | open input | SM-T01 + SM-T02 + SM-T03 |
| SM-T07 | `T3_GGH_ALMOST_SURE_LIFT` · §9<br>μ(Reg ∖ A) = 0. Sufficient route via the countable window gaps and global realization. A direct proof of this global null-gap statement can replace that route. | open goal | SM03 + SM-T01 + SM-T03 + SM-T04 + SM-T05 + SM-T06 |
| SM-T08 | `T3_FIXED_LAW_BUDGET_COVERAGE` · §3<br>K_T = sup_n B_{T,n}(a,τ_Q(a,ν)). Prove lim_{M→∞} μ_T(K_T > M) = 0. | open input | SM-T01 + SM-T02 |
| SM-T09 | `T3_STRONG_MEASUREMAN` · §3<br>μ_T(A_T) = 1. The listed route is independent of the other domain. It permits a nonempty null exceptional set. | open goal | SM01 + SM-T01 + SM-T02 + SM-T03 + SM-T07 + SM-T08 **or** SM-T10 + SM-T07 + SM-T08 |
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

- **SM-T01.** The fixed Fourier law is a centered, nondegenerate Gaussian with full support in the smooth topology. Its physical Fourier observations have covariance `exp(−2|k|²)` on the diagonal. The sample and field laws have measurable native actions, budget sections and maximal lifetime. A measurable original-trace map from a standard Borel witness type gives a completed-measurable admission event. The selected global witness still needs such a readout or another proof of its event measurability. These results passed the normal Lake build and independent reimport at `1dc3537`. [Fixed Gaussian](../B-Tier-Major-Major/StrongMeasuremanFixedLaw.lean) · [Full support](../B-Tier-Major-Major/StrongMeasuremanFullSupport.lean) · [Lifetime and original trace](../B-Tier-Major-Major/StrongMeasuremanFixedTrace.lean)
- **SM-T03–07.** Each classical torus prefix gives the exact registered nonlinear graph equation at the original datum. Global ordinary solutions give compatible native force coordinates with a uniform half-line bound. The selected global chart family, its sound readout and its almost-sure lift remain to be identified. [Physical graph hits](../B-Tier-Major-Major/StrongMeasuremanPhysicalHit.lean) · [Selected charts and overlaps](../B-Tier-Major-Major/StrongMeasuremanPhysicalSelection.lean)
- **SM-T08.** For every positive viscosity and every positive threshold, the fixed Gaussian assigns positive probability to ordinarily regular draws whose supremum of native cutoff actions is below that threshold. The remaining estimate is that the probability *above* a growing threshold tends to zero. [Positive budget sector](../B-Tier-Major-Major/StrongMeasuremanGaussianSmallSector.lean) · [Conditional finite-certificate estimates](../B-Tier-Major-Major/T3_ConditionalCertificateMass.txt)
- SM-T02 is proved for the canonical spherical Galerkin family and its datum-dependent QFB horizon. [Native action dichotomy](../PriorityBase/CanonicalIdentities/XRegular/StrongMeasuremanBudget.lean)
- SM-T10 and SM03 have opt-in native builds. Their hypotheses are explicit. [Finite sections](../B-Tier-Major-Major/StrongMeasuremanFiniteSections.lean) · [Window realization](../B-Tier-Major-Major/StrongMeasuremanWindows.lean)
- [AllDimensions](../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/AllDimensions.lean) states the whole-space inputs for SM-R02. The datum class is Schwartz.
- [GGH M1–M5](../docs/UNFORCED.md) provides the intended readout and trajectory interfaces. The local tangent Lie algebra and a transported Hilbert metric do not prove probability-one admission.
- [D1-TRANSFER](subspines/D1-TRANSFER.md) concerns universal obstruction transfer. [measureman_B](../B-Tier-Mejor/measureman_B.txt) varies the law. Neither supplies the fixed-law directional estimates.
