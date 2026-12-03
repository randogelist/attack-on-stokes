# E4 · B-Tier instructions for the action route

At one fixed dimension, domain and positive viscosity, prove that breakdown is null and that almost every regular datum is the original trace of a selected global witness. Node 15 combines those results into `FrontierAt μ M`. Keep the resulting `ActionRoute μ M` for E5. Use E0’s probability law, global model, measurable admission proof `hA` and trace soundness proof `hs` throughout. [E0 handoff](../../E0_Objects/B-Tier/INSTRUCTIONS.md) · [E4 public module](../MMActionRoute.lean)

## Instructions in dependency order

| Paper node | Proof to construct | Acceptance condition |
|---|---|---|
| [12 · Physical cutoff criterion](node_12_physical_cutoff_criterion.txt) | Choose `B m n a` for test `m`, cutoff `n` and original datum `a`. Write `Kₘ(a) = supₙ B m n a`. Prove `hB : ∀ m n, Measurable (B m n)` and identify regularity with infinite maximal lifespan for the chosen physical model. | `hbreak` puts every irregular datum in some event `Kₘ = ∞`. For `hescape`, prove that on **every** such event the full sequence `B m n a` tends to infinity. With deterministic tests use horizons `m + 1` to cover all finite lifespans. |
| [13 · Fixed-law action estimate](node_13_fixed_law_action_estimate.txt) | For each test choose a strictly increasing cutoff subsequence `φ`. For every real `ε > 0`, find a natural threshold `L` such that, for all sufficiently late `j`, the probability of `B m (φ j) a > L` is at most `ε`. | Return `htight : ∀ m, ∃ φ, StrictMono φ ∧ tightAlong μ (B m) φ`. The subsequence may depend on the test and the fixed triple. It must work across all tolerances and all sampled data. The law stays fixed. |
| [14 · Global regular-trace lift](node_14_global_regular_trace_lift.txt) | After nodes 01 and 03, lift each regular datum outside one null set to a selected global witness with that exact initial trace. Alternatively, use nodes 05, 06 and [10 · Regular window data](node_10_regular_data_on_a_window.txt) to build the lift from compatible finite-window witnesses. | Return `hlift : μ (M.regular ∖ M.admitted) = 0`. In the window construction, prove the trace inclusion on each window, preserve it under restriction and realize the family in E0’s selected global space. |
| [15 · Physical assembly](node_15_physical_assembly.txt) | Use escape and tightness to obtain `μ {a ∣ Kₘ(a) = ∞} = 0` for each test. Countable subadditivity and `hbreak` give `μ M.regularᶜ = 0`. Transfer full mass from regular data to admitted data using `hlift`. | Supply the two separate inputs `hA : MeasurableSet M.admitted` and `hs : M.admitted ⊆ M.regular`. The conclusion is measurable, sound admission with probability one. |

For the paper’s failure identity, write `A = M.admitted` and `R = M.regular`. Soundness gives the disjoint decomposition `Aᶜ = Rᶜ ∪ (R ∖ A)`. With both events measurable in the chosen probability space, the failure probability is the sum of breakdown mass and regular-but-unadmitted mass. In the single-budget specialization, first identify `R = {a ∣ K(a) < ∞}`. The finite-section theorem then identifies the two real-valued limits with those two masses. [finiteSection_failure_identity](../../../B-Tier-Major-Major/StrongMeasuremanFiniteSections.lean#L45) · [full_of_null_gap](../../dependencies/MMObjects.lean#L31)

## Project endpoint index

| Work | Project declarations | What they supply |
|---|---|---|
| 12 · Measurable actions on 𝕋³ | [torusBudgetAction](../../../B-Tier-Major-Major/StrongMeasuremanTorus.lean#L21) · [measurable_periodicCodeBudgetAction](../../../B-Tier-Major-Major/StrongMeasuremanDatum.lean#L99) | For field code `z`, take `B m n z = torusBudgetAction ν hν n (periodicCodeDatum z)` for every `m`. The spherical cutoff is `n + 1`. Its QFB horizon is computed from the original field, and measurability includes that dependence. |
| 12 · Detection and escape on 𝕋³ | [T3_NATIVE_ACTION_DICHOTOMY](../../../PriorityBase/CanonicalIdentities/XRegular/StrongMeasuremanBudget.lean#L85) · [T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP](../../../PriorityBase/CanonicalIdentities/XRegular/StrongMeasuremanBudget.lean#L74) · [torusBudgetAction_escape](../../../B-Tier-Major-Major/StrongMeasuremanTorus.lean#L25) | Strict QFB restart makes this one repeated test sufficient. Irregularity forces infinite supremum. The escape theorem proves that the cutoff sequence eventually exceeds each finite threshold there. |
| 13 · Turn a tail estimate into the field E4 needs | [tightAlong](../../../B-Tier-Major-Major/StrongMeasuremanFiniteSections.lean#L112) · [budget_coverage_iff_exists_tight_subsequence](../../../B-Tier-Major-Major/StrongMeasuremanFiniteSections.lean#L170) · [infiniteBudget_null_iff_exists_tight_subsequence](../../../B-Tier-Major-Major/StrongMeasuremanFiniteSections.lean#L135) | With the measurable physical cutoffs and full-sequence escape, vanishing of the fixed-law supremum tail gives a tight subsequence. Conversely, a tight subsequence makes the infinite-budget event null. |
| 13 · Quantitative target on 𝕋³ | [strong_iff_budget_coverage](../../../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean#L64) · [strong_iff_finiteGaussian](../../../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean#L77) · [nativeBudget_probability_of_certificates](../../../B-Tier-Major-Major/StrongMeasuremanCertificateProbability.lean#L177) | The finite-Gaussian formulation asks, for every `ε > 0`, for one finite threshold with marginal tails below `ε` at arbitrarily late cutoffs. The certificate bound is available once a high-mass union of certificates controls the common native budget. The open SM-T08 estimate is that the fixed field law assigns vanishing probability to `{z ∣ RegisteredTorus.budget ν hν z > L}` as the natural threshold `L` grows. |
| 14 · Original-trace lift | [T3_GGH_ALMOST_SURE_LIFT](../../../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean#L42) · [measurableSet_admitted](../../../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean#L27) · [field_event_eq_regular](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalFamilyLaw.lean#L18) | On E0’s matched three-torus field model, these supply the precise null gap, measurable admission and the identification with ordinary regularity. For the window alternative, [measure_regular_gap_eq_iSup](../../../B-Tier-Major-Major/StrongMeasuremanWindows.lean#L46) needs a realization of the selected global trace and the regular-to-window gaps. |
| 15 · Pointwise closure and family assembly | [ActionRoute](../../dependencies/MMActionRoute.lean#L19) · [frontier_of_actions](../../dependencies/MMActionRoute.lean#L27) · [MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes](../../dependencies/MMFrontier.lean#L24) | Build the action route in constructor order. Use it pointwise and pass it to the right-hand branch of the E5 disjunction for this case and viscosity. |

## Other domains and optional transfer

For ℝ³, fix the prescribed law on solenoidal Schwartz data and test the native Friedrichs cutoffs at every positive integer horizon. The whole-space bridge takes a maximal front, a Friedrichs family and estimates as inputs. Identify its Fourier criterion with the specific physical actions to be measured, prove measurability in the original datum, and establish detection and eventual escape for those actions. The register keeps fixed-law coverage (SM-R08) and the original-trace lift (SM-R07) open. Apply the same checks to each further dimension claimed. [WholeSpaceInputs](../../../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/AllDimensions.lean#L26) · [wholeSpace_datum](../../../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/AllDimensions.lean#L44) · [Whole-space register](../../../endpoints/STRONG_MEASUREMAN_THEOREMS.md#whole-space-companion)

For the whole-space detection and escape step, instantiate `ActionComparison` with the physical cutoff integrals. Its escape theorem gives full-sequence escape at and beyond the maximal lifespan. To apply it on every infinite-supremum event, also show that all individual cutoff actions are finite and that the late cutoffs have a uniform bound before the lifespan. The three-dimensional Friedrichs estimate supplies a preterminal enstrophy bound given the evolution, family and approximation estimates. Measurability in the initial datum still needs a separate proof. [ActionComparison.escape](../../../PriorityBase/CanonicalIdentities/XRegular/Action.lean#L127) · [euclidean_three_before_front](../../../PriorityBase/H0108/PriorityBase/DimensionalEnstrophy.lean#L105)

For optional node 18, fix the **direction** and both laws. For each target horizon and tolerance, exhibit a finite source horizon, a finite comparison constant and a threshold transformation tending to infinity. The horizon and constant must stay fixed as the threshold grows. Prove the eventual one-sided tail inequality, use the source bound, and then discharge the target’s lift and soundness. A reverse transfer requires its own comparison. [Directed transfer packet](node_18_directed_transfer.txt) · [Directional estimates in the register](../../../endpoints/STRONG_MEASUREMAN_THEOREMS.md#directed-transfers-and-equivalence)

## Lean handoff to E5

With the public E4 and E5 modules imported and the endpoint namespace open, the pointwise proof takes this form.

```lean
have ha : ActionRoute μ M := ⟨B, hB, hbreak, hescape, htight, hlift⟩
exact frontier_of_actions μ M hA hs ha
```

If action proofs are available for the whole family, use the following term. For a mixed family select `Or.inr ha` only at triples using E4 and supply E3’s `Or.inl hw` at the others. The family of laws is indexed by the dimension and domain `i`. The model and route also depend on `ν`. [E5 assembly](../../E5_Frontier/README.md)

```lean
MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes D μ M hA hs
  (fun i ν => Or.inr ⟨B i ν, hB i ν, hbreak i ν, hescape i ν, htight i ν, hlift i ν⟩)
```

Build both public modules from `PriorityBase/CanonicalIdentities`. For a physical specialization, import its declarations in a fresh client and check that all fields use the same law, action, regularity predicate and trace. [All-dimensions plan](../../ASSEMBLY_PLAN.md)

```sh
lake --no-cache build +MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E4_ActionRoute.MMActionRoute +MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E5_Frontier.MMFrontier
```
