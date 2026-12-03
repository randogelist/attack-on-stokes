# E5 · B-Tier assembly instructions for the all-dimensions frontier

[Node 16 · Frontier](node_16_frontier.txt) takes a proof from node 09 or node 15 at each dimension, domain and positive viscosity. Its output, `FrontierSchema D μ M`, says that the original traces of the selected global witnesses form a measurable set of probability one contained in the ordinary global regularity set. The conditional assembly compiles. The physical all-dimensions claim remains open. [Public E5 module](../MMFrontier.lean) · [Assembly plan](../../ASSEMBLY_PLAN.md)

## Instructions in dependency order

| Step | What to assemble | Project declarations and packets |
|---|---|---|
| 1 · Fix one law per case | Write `i = (d, Ω)`, with `2 ≤ d` and `Ω` either the torus or whole space. Take `D i` to be the smooth mean-zero solenoidal periodic core or the solenoidal Schwartz core, respectively. Supply its measurable space and `IsProbabilityMeasure (μ i)`. Identify the prescribed centered full-support Gaussian and covariance on that space. Keep this law fixed across viscosities, horizons and cutoffs. | [Case](../../dependencies/ConditionalCore.lean#L15) · [Viscosity](../../dependencies/MMObjects.lean#L16) · [E0 fixed-law instructions](../../E0_Objects/B-Tier/INSTRUCTIONS.md) |
| 2 · Match the witness and datum | For each `i ν`, define `M i ν` from the selected global GGH witnesses, their readout at time zero and ordinary global regularity for the unforced NSE. Identify the physical admission event with the range of that readout on `D i`. Supply `hA i ν` for measurability and `hs i ν` for soundness. If the event proof uses the completed law, use that same measurable space for the route. | [Model](../../dependencies/MMObjects.lean#L19) · [Model.admitted](../../dependencies/MMObjects.lean#L24) · [FrontierAt](../../dependencies/MMObjects.lean#L27) |
| 3W · Use node 09 where window estimates are available | Supply the windows, costs, measurable finite trace sets, restriction of global traces to every window, full finite-section coverage at each horizon and a null gap between all-window and selected global admission. Package these as `hw : WindowRoute (μ i) (M i ν)` and return `Or.inl hw`. | [Node 09](../../E3_WindowRoute/B-Tier/node_09_window_assembly.txt) · [WindowRoute](../../dependencies/MMWindowRoute.lean#L15) · [frontier_of_windows](../../dependencies/MMWindowRoute.lean#L22) · [E3 instructions](../../E3_WindowRoute/B-Tier/INSTRUCTIONS.md) |
| 3A · Use node 15 where action estimates are available | Supply measurable cutoff actions, detection of breakdown, escape of the full sequence when its supremum is infinite, a tight increasing cutoff subsequence for each test, and the null original-trace lift gap. Package these as `ha : ActionRoute (μ i) (M i ν)` and return `Or.inr ha`. | [Node 15](../../E4_ActionRoute/B-Tier/node_15_physical_assembly.txt) · [ActionRoute](../../dependencies/MMActionRoute.lean#L19) · [frontier_of_actions](../../dependencies/MMActionRoute.lean#L27) · [E4 instructions](../../E4_ActionRoute/B-Tier/INSTRUCTIONS.md) |
| 4 · Assemble node 16 | Construct `hr : ∀ i ν, WindowRoute (μ i) (M i ν) ∨ ActionRoute (μ i) (M i ν)`. Keep the route witness from step 3W or 3A. Apply the public E5 theorem to `D μ M hA hs hr`. Its implementation selects the corresponding pointwise proof at each `i ν`. | [frontierOfRoutes](../../dependencies/ConditionalCore.lean#L43) · [MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes](../../dependencies/MMFrontier.lean#L24) · [FrontierSchema](../../dependencies/MMFrontier.lean#L20) |
| 5 · Pass the frontier to node 17 | Specialize the result to `frontier i ν`. E6 gives two null sets under `μ i` at that viscosity, one for breakdown and one for regular data outside the selected trace image. The full-measure event may depend on `ν`. | [sparse_exceptions](../../dependencies/MMExceptions.lean#L13) · [Node 17](../../E6_Exceptions/B-Tier/node_17_sparse_exceptions.txt) |

## Physical project endpoint index

| Case | What the project supplies | What to prove for node 16 |
|---|---|---|
| Unit 𝕋³ · first target (SM-T09) | The fixed field law, measurable admission and the identity between the selected trace event and ordinary regularity are available. [fieldLaw](../../../B-Tier-Major-Major/StrongMeasuremanFixedLaw.lean#L61) · [measurableSet_admitted](../../../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean#L27) · [field_event_eq_regular](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalFamilyLaw.lean#L18) | For node 15, prove SM-T08 at arbitrary positive viscosity. The fixed-law probability that the supremum of the native cutoff actions exceeds a growing threshold must tend to zero. This supplies tightness for the matched E4 actions. For node 09, finite-section coverage at every integer horizon remains the mass estimate to supply. [strong_iff_budget_coverage](../../../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean#L64) · [budget_coverage_iff_exists_tight_subsequence](../../../B-Tier-Major-Major/StrongMeasuremanFiniteSections.lean#L170) · [sample_full_iff_all_windows](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalWindowLaw.lean#L79) |
| ℝ³ · whole-space target (SM-R09) | The Euclidean construction gives a candidate centered full-support reference Gaussian on solenoidal Schwartz data. Its large-data probability limit uses rescaled laws. The register specifies the native whole-space trace and action obligations. [measureman_euclid](../../../B-Tier-Mejor/MeasuremanEuclideanNativeEvent.lean#L224) · [Whole-space register](../../../endpoints/STRONG_MEASUREMAN_THEOREMS.md#whole-space-companion) | Identify the reference covariance and prove measurable, sound admission for the selected global witness. On the action route, instantiate the Friedrichs criterion and prove fixed-law coverage at each integer horizon (SM-R08) and the original-trace lift (SM-R07). For a transfer from 𝕋³, supply a proved source result and the directed fixed-law comparison, then check the target trace and lift. [Node 18 · Directed transfer](../../E4_ActionRoute/B-Tier/node_18_directed_transfer.txt) · [Transfer register](../../../endpoints/STRONG_MEASUREMAN_THEOREMS.md#directed-transfers-and-equivalence) |
| 𝕋² · periodic two-dimensional estimate | A supplied periodic Galerkin tower has finite action. A family of per-datum analytic inputs yields ordinary regularity for every periodic datum at the chosen viscosity. [torus_two_finiteAction](../../../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Action.lean#L61) · [nseB_two_of_inputs](../../../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Action.lean#L66) | Construct those inputs and match the law and selected original-trace witnesses. For E4, show that the chosen cutoffs satisfy its measurability, escape and tightness fields, and provide the lift. The ℝ² case needs its own route. |
| ℝ² and both domains for d ≥ 4 | The dimension-parametric periodic and Euclidean action criteria relate ordinary regularity of a datum to finite action for a supplied tower or Friedrichs family, given the corresponding analytic hypotheses. [periodic_datum_iff_finiteAction](../../../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Action.lean#L19) · [wholeSpace_datum_iff_finiteAction](../../../LeanCutout/Library/Modified-NSE-4330-v2.25/src/ModifiedNSE/Action.lean#L23) | Supply the domain-specific front, approximation estimates, fixed law and trace comparison. Finish one route for every remaining case and every positive viscosity. A proof uniform in `d` may cover several rows. [Dimensional bridge index](../../../endpoints/DIMENSIONAL_BRIDGE_GRAPH.md#external-theorem-inputs-by-dimension-and-domain) |

## Lean handoff and acceptance

This client illustrates a mixed family using window proofs on the torus and action proofs on whole space. Both are explicit hypotheses. A physical implementation can choose its route separately at each viscosity.

```lean
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.Main
open MeasureTheory Set StrongMeasureman StrongMeasureman.AllDimensions

variable (D : Case → Type) [∀ i, MeasurableSpace (D i)]
variable (μ : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (μ i)]
variable (M : ∀ i, Viscosity → Model (D i))

example
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (hs : ∀ i ν, (M i ν).admitted ⊆ (M i ν).regular)
    (torusWindows : ∀ d ν, WindowRoute (μ (d, .torus)) (M (d, .torus) ν))
    (wholeSpaceActions : ∀ d ν, ActionRoute (μ (d, .wholeSpace)) (M (d, .wholeSpace) ν)) :
    FrontierSchema D μ M ∧ ∀ i ν,
      (μ i) (M i ν).regularᶜ = 0 ∧ (μ i) ((M i ν).regular \ (M i ν).admitted) = 0 := by
  have hr : ∀ i ν, WindowRoute (μ i) (M i ν) ∨ ActionRoute (μ i) (M i ν) := by
    rintro ⟨d, dom⟩ ν
    cases dom with
    | torus => exact Or.inl (torusWindows d ν)
    | wholeSpace => exact Or.inr (wholeSpaceActions d ν)
  have frontier : FrontierSchema D μ M :=
    MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes D μ M hA hs hr
  exact ⟨frontier, fun i ν => sparse_exceptions (μ i) (M i ν) (frontier i ν)⟩
```

With a separate import of `MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.ConditionalClosure`, `conditionalClosureOfRoutes D μ M hA hs hr` gives the same frontier and both nullities. Use `conditionalClosureOfNodes` when supplying the seven endpoint proofs individually. [conditionalClosureOfRoutes](../../ConditionalClosure.lean#L70) · [conditionalClosureOfNodes](../../ConditionalClosure.lean#L47)

From `PriorityBase/CanonicalIdentities`, run `lake --no-cache build StrongMeasuremanAllDimensions`. For a physical specialization, import its module in a fresh Lean client and check the conclusion at its stated dimension, domain and viscosity. Record the law, selected trace and route declaration there. To close node 16, the final theorem must construct `hA`, `hs` and `hr` for the prescribed physical family and discharge the estimates its routes require. [Package targets](../../../PriorityBase/CanonicalIdentities/lakefile.toml) · [Three-torus verification plan](../../../endpoints/T3_STRONG_MEASUREMAN_PLAN.md#final-verification)
