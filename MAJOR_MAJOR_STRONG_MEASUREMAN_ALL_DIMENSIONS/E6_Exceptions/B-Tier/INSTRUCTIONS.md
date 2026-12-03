# E6 · B-Tier assembly instructions for sparse exceptions

[Node 17 · Sparse exceptions](node_17_sparse_exceptions.txt) consumes the frontier from node 16. For each fixed dimension, domain and positive viscosity, it proves that both the breakdown set and the set of regular data without an original-trace witness have measure zero under the prescribed law. [Public E6 module](../MMExceptions.lean) · [E5 assembly instructions](../../E5_Frontier/B-Tier/INSTRUCTIONS.md)

## Node 17 · Instructions in dependency order

| Step | What to do | Project declarations |
|---|---|---|
| 1 · Specialize the frontier | Take `frontier i ν` from E5 and use `μ i` and `M i ν` throughout. Write `R = M.regular` and `A = M.admitted = Set.range M.trace` for this model. The frontier gives measurable `A`, soundness `A ⊆ R`, and `μ A = 1`. | [Node 16](../../E5_Frontier/B-Tier/node_16_frontier.txt) · [FrontierSchema](../../dependencies/MMFrontier.lean#L20) · [FrontierAt](../../dependencies/MMObjects.lean#L27) · [Model.admitted](../../dependencies/MMObjects.lean#L24) |
| 2 · Identify the two failures | An irregular datum belongs to `B = Rᶜ`. A regular datum with no original-trace witness belongs to `L = R ∖ A`. Soundness gives `B ⊆ Aᶜ`. Splitting on membership in `R` gives the disjoint union `Aᶜ = B ∪ L`. | [exceptions_of_conull_trace](../TraceExceptions.lean#L9) |
| 3 · Derive both nullities | Apply `prob_compl_eq_zero_iff` to measurability and full mass of `A` to get `μ Aᶜ = 0`. Both failures are subsets of this null set. The native proof uses downward closure of the null ideal and trace soundness on each witness. The public theorem interprets the result for a probability measure. | [NullIdeal](../../../B-Tier-Major-Major/StrongMeasuremanNullSets.lean#L9) · [Conull](../../../B-Tier-Major-Major/StrongMeasuremanNullSets.lean#L44) · [measureNullIdeal](../../../B-Tier-Major-Major/StrongMeasuremanProbability.lean#L13) · [sparse_exceptions](../../dependencies/MMExceptions.lean#L13) |
| 4 · Record the result at its proved scope | Keep both equalities and their case and viscosity. The law stays fixed for the dimension and domain. The exceptional sets can depend on viscosity. A zero measure gives neither a count of the exceptional data nor an existence decision. | [Seven-node closure](../../ConditionalClosure.lean) · [SM04 register](../../../endpoints/STRONG_MEASUREMAN_THEOREMS.md#shared-probability-and-ggh-lemmas) |

### Lean handoff from E5

```lean
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.Main
open MeasureTheory Set StrongMeasureman StrongMeasureman.AllDimensions

example (D : Case → Type) [∀ i, MeasurableSpace (D i)]
    (μ : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (μ i)]
    (M : ∀ i, Viscosity → Model (D i)) (h : FrontierSchema D μ M)
    (i : Case) (ν : Viscosity) :
    (μ i) (M i ν).regularᶜ = 0 ∧ (μ i) ((M i ν).regular \ (M i ν).admitted) = 0 :=
  sparse_exceptions (μ i) (M i ν) (h i ν)
```

With a separate import of `MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.ConditionalClosure`, `(conditionalClosureOfRoutes D μ M hA hs hr).2 i ν` yields the same pair directly from the route family. Use the first projection of the closure when the frontier itself is also needed. [conditionalClosureOfRoutes](../../ConditionalClosure.lean#L70)

## Physical specialization and the optional topological conclusion

| Task | Project endpoint and scope | Remaining work |
|---|---|---|
| Identify the exceptional sets on 𝕋³ | For the registered field model the selected global trace event equals ordinary regularity, so the lift gap is empty and its nullity is already proved. Failure of admission is exactly the event that the native budget is infinite. [field_event_eq_regular](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalFamilyLaw.lean#L18) · [T3_GGH_ALMOST_SURE_LIFT](../../../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean#L42) · [failure_eq_infinite_budget](../../../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean#L51) | The remaining periodic input for null breakdown is SM-T08, vanishing of the fixed-law budget tail. A frontier for ℝ³ or another dimension needs the corresponding law and selected trace. [strong_iff_budget_coverage](../../../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean#L64) · [E5 physical case index](../../E5_Frontier/B-Tier/INSTRUCTIONS.md#physical-project-endpoint-index) |
| Identify the finite-lifespan sets | For the chosen topology on the physical datum space, identify `R = {a ∣ T*(a) = ∞}`. Then `B` is the union of `Fₙ = {a ∣ T*(a) ≤ n+1}` over natural `n`. On 𝕋³ the native regularity theorem uses a maximal classical front, and the window theorem identifies the strict lifespan superlevel on original field codes. [regular3_iff_lifetime_top](../../../PriorityBase/CanonicalIdentities/XRegular/Terminal.lean#L24) · [codeWindow_eq_lifetime](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalWindowLaw.lean#L41) | Prove lower semicontinuity of the **lifespan** in this topology, or directly prove that each `Fₙ` is closed. The registered lifetime lemma gives measurability. The project’s joint-regularity lemma takes finite-horizon openness as a hypothesis. [measurable_lifetime](../../../B-Tier-Major-Major/StrongMeasuremanFixedTrace.lean#L30) · [measurableSet_jointRegularity](../../../B-Tier-Mejor/MeasuremanGaussian.lean#L211) |
| Prove breakdown is meagre | Each `Fₙ ⊆ B` is null by node 17. Full support makes every nonempty open set have positive measure, so each closed `Fₙ` has empty interior and is nowhere dense. Their countable union is meagre. On the registered 𝕋³ law, use its positive-open-set instance. [fieldLaw_isOpenPosMeasure](../../../B-Tier-Major-Major/StrongMeasuremanFullSupport.lean#L15) | Match full support to the same law and topology. If `R` itself is open, `B` is closed and nowhere dense. A category conclusion for the lift gap would require its own argument. |

The following standalone client checks the countable-union step. For a physical application, instantiate `F` with the finite-lifespan sets above and rewrite their union as breakdown.

```lean
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set

example {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    (μ : Measure D) [Measure.IsOpenPosMeasure μ] (F : ℕ → Set D)
    (hc : ∀ n, IsClosed (F n)) (hz : ∀ n, μ (F n) = 0) :
    (∀ n, IsNowhereDense (F n)) ∧ IsMeagre (⋃ n, F n) := by
  have hn (n : ℕ) : IsNowhereDense (F n) := by
    rw [IsNowhereDense, (hc n).closure_eq]
    exact μ.interior_eq_empty_of_null (hz n)
  exact ⟨hn, isMeagre_iUnion fun n => (hn n).isMeagre⟩
```

## Independent companion instructions

### 19 · Universal constructive admission

1. Fix a case and a positive viscosity. For every original datum `a`, construct a selected global witness `w`, verify the full half-line admission conditions, and prove `M.trace w = a`. This yields `Function.Surjective M.trace`. [Node 19](node_19_universal_constructive_admission.txt) · [Node 00 · Common objects](../../E0_Objects/B-Tier/node_00_common_objects.txt)
2. Check the domain of any existing construction. The representation theorem takes a graph-regular datum and an approximation hypothesis. The periodic construction takes an existing global smooth orbit. Extending the construction to every original datum remains open. [GGH_REGULAR_REPRESENTATION_SURJ](../../../Spine/M07/RegularRepresentation.lean#L150) · [exists_of_orbit](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean#L180) · [Unforced M7 work plan](../../../docs/UNFORCED.md)
3. Combine universal original-trace admission with soundness to obtain `A = R = Set.univ`. The construction must apply at every parameter triple claimed by node 19. [Node 03 · Exact sound readout](../../E0_Objects/B-Tier/node_03_exact_sound_readout.txt)

### 20 · Heisenberg–Ehrenfest witness

1. Fix one unforced datum, one positive viscosity and one finite physical horizon `H > 0`. Seek nonnegative lower bounds on the actual action densities along cutoffs `nⱼ → ∞`, with integrals on `[0,H]` tending to infinity. Justify the uncertainty inequality in the chosen domain and derive the bounds from the confinement observable’s physical-time evolution, including pressure and viscosity. [Node 20](node_20_heisenberg–ehrenfest_witness.txt) · [Node 00 · Common objects](../../E0_Objects/B-Tier/node_00_common_objects.txt)
2. Use the resulting infinite supremum and node 12’s finite bound before the maximal lifespan to infer `T*(a) ≤ H`. On 𝕋³ the fixed-horizon theorem supplies this implication. A single such breakdown contradicts sound universal admission. Refuting almost-sure admission by this route requires positive failure mass under the prescribed law. [Node 12 · Physical cutoff criterion](../../E4_ActionRoute/B-Tier/node_12_physical_cutoff_criterion.txt) · [T3_SUP_ACTION_LT_TOP_IFF_BEFORE](../../../PriorityBase/CanonicalIdentities/XRegular/StrongMeasuremanBudget.lean#L38)
3. If using the periodic stopped-drift theorem, supply its witness on the canonical cutoff family. Its conditional conclusion rules out universal periodic regularity. To use peak enstrophy growth for the integral test in step 1, also bound the time spent at large enstrophy. The stopped witness remains open. [StoppedCommutatorBound](../../../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/Definitions.lean#L146) · [EHRENFEST_OBSTRUCTION](../../../LeanCutout/Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/Root.lean#L14)

**Lean acceptance for node 20.** At a fixed viscosity, apply `T3_HEISENBERG_EHRENFEST_OBSTRUCTION ν hν` to `⟨a, H, hH, htop⟩`, where `hH : 0 < H` and `htop` proves that the supremum of the native cutoff actions is infinite. For the lower-density test, obtain `htop` with `iSup_action_eq_top_of_lower_integrals hbelow hdiv`. For the historical stopped-drift test, `torus_action_pass_of_stopped ν hν a hStopped` supplies it at `H = 1 / gamma`. The latter proof uses the stopped-front theorem and the preterminal action criterion on the same datum. For other domains, `heisenbergEhrenfest_obstruction` takes the corresponding sound trace, regularity-to-infinite-lifespan implication and preterminal action bound. [General conditional proof](../HeisenbergEhrenfest.lean) · [Periodic conditional proof](../TorusHeisenbergEhrenfest.lean)

**Acceptance for node 17.** From `PriorityBase/CanonicalIdentities`, run `lake --no-cache build StrongMeasuremanAllDimensions` and compile the E5 handoff above with `lake env lean` on a fresh client file. For a physical claim, instantiate the frontier with that case’s proved law and original-trace model. Record both equalities at the claimed viscosity. Nodes 19 and 20 can remain open when node 17 is complete. [Package targets](../../../PriorityBase/CanonicalIdentities/lakefile.toml) · [Dependency register](../../../endpoints/MAJOR_MAJOR_SPINE.json)
