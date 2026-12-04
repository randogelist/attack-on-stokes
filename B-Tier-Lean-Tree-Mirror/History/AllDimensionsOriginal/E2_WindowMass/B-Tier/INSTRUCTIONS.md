# E2 · B-Tier instructions for the mass of all windows

For one dimension, domain and positive viscosity, deliver **node 08 and either node 06 or node 07**. Node 08 gives full mass on each finite window. Nodes 06 and 07 give two ways to show that almost every datum admitted on *all* windows has a witness in the global model selected by E0. E3 needs both conclusions for the same law, witnesses and original trace. [E0 model and law](../../E0_Objects/B-Tier/INSTRUCTIONS.md) · [E1 sections and restriction](../../E1_Sections/B-Tier/INSTRUCTIONS.md) · [E2 public module](../MMWindowMass.lean)

## Start from E1’s mass identity

Write `S m k = finiteTraces W c m k`, `A m = W.admitted m`, `G = ⋂ m, A m` and `A∞ = M.admitted`. Fix E0’s probability measure `μ`. Obtain E1’s proof `hS : ∀ m k, MeasurableSet (S m k)` and its identification of these sections with the physical chart tests. At each horizon the sections increase to the whole window as the budget grows. The admitted windows decrease as the horizon grows. Thus `window_mass μ W c hS` gives **μ G = infₘ supₖ μ(S m k)**. The budget may depend on the horizon. Keep E1’s inclusion `A∞ ⊆ G` for E3. [finiteTraces_exhaust](../../dependencies/MMSections.lean#L21) · [admitted_antitone](../../../B-Tier-Major-Major/StrongMeasuremanWindowSets.lean#L22) · [window_mass](../../dependencies/MMWindowMass.lean#L18)

## 06 or 07 · Supply the realization gap

| Route | Work to do | Proof to hand off |
|---|---|---|
| **06 · Exact** | Starting from a datum in `G`, use trace-preserving restriction to obtain a compatible family. For `R : W.Realization M.trace`, give `atWindow` and `trace_preserved` for the selected global witnesses. For `realize`, construct a selected global witness for every compatible family, with the prescribed restrictions. Verify any half-line norm or admission bound on the same trajectory, uniformly in horizon if the model requires it. | The range of `M.trace` equals `G`. Apply `null_gap_of_realization μ W M R` to obtain `μ (G ∖ A∞) = 0`. [Node 06](node_06_selected_global_realization.txt) |
| **07 · Almost sure** | Exhibit one measurable set `N` with `μ N = 0`. For every `a ∈ G ∖ N`, produce a selected global witness whose original trace is `a`. If finite stages have exceptional sets, take their countable union and still prove that the surviving family realizes a global witness. | Show `G ∖ A∞ ⊆ N`: outside `N`, the witness would place the datum in `A∞`. Apply `measure_mono_null` to this inclusion. E0 supplies measurability of `A∞` in the same space. `N` may depend on the case and viscosity. [Node 07](node_07_almost_sure_realization.txt) |

With `MeasureTheory` and `Set` open, the node 07 handoff can be checked independently for any measure. Take `A = M.admitted` in the application.

```lean
example {D : Type*} [MeasurableSpace D] (μ : Measure D) (G A N : Set D)
    (hlift : G \ N ⊆ A) (hN : μ N = 0) : μ (G \ A) = 0 := by
  apply measure_mono_null _ hN
  intro a ha
  by_contra hn
  exact ha.2 (hlift ⟨ha.1, hn⟩)
```

## 08 · Prove finite chart coverage under the fixed law

1. **Fix a horizon and tolerance.** Given Lean horizon index `m` and real `0 < ε < 1`, find a Lean budget `k` and a finite list of valid charts at paper horizon `m + 1` and budget `K = k + 2`. For each chart use E1’s size bound and strict margin `γ < 1 − 1/K`. Prove that the union of its passing events lies in `S m k` by constructing the selected witnesses with their original data. [Node 08](node_08_finite_chart_mass.txt)
2. **Bound the mass of the union.** Show it exceeds `1 − ε` under `μ`, accounting for overlaps. For open chart tests in a second-countable data space, a countable subcover and continuity from below allow finite unions to approximate the section’s mass. A quantitative argument must still produce arbitrarily high mass for each horizon. [Finite Gaussian test](../../../B-Tier-Major-Major/T3_GalerkinCover.txt)
3. **Pass to the supremum.** By inclusion the same lower bound holds for `μ (S m k)`. As `ε` tends to zero this gives a lower bound of one for the supremum over `k`. The probability law supplies the upper bound. Return `hcover : ∀ m, (⨆ k, μ (finiteTraces W c m k)) = 1`. Record the chart-to-section inclusion and the estimate separately so another case can reuse either proof.

## Project endpoint index

| Use | Project declarations | Scope and remaining work |
|---|---|---|
| Compatible classes and selected witnesses | [exists_family_of_mem_iInter](../../../B-Tier-Major-Major/StrongMeasuremanWindowSets.lean#L24) · [Realization](../../../B-Tier-Major-Major/StrongMeasuremanWindowCore.lean#L78) · [range_global_eq_iInter](../../../B-Tier-Major-Major/StrongMeasuremanWindowSets.lean#L30) · [null_gap_of_realization](../../dependencies/MMWindowMass.lean#L33) | The first result constructs the compatible classes. The equality and null gap require realization in E0’s specified witness space. |
| Exact realization on the unit three-torus | [PhysicalFamily.Global](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean#L115) · [PhysicalFamily.realization](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean#L124) · [PhysicalFamily.agrees](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean#L133) · [range_trace_eq_iInter](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean#L202) | The registered model (SM-T05) realizes the family by an ordinary half-line solution at the original datum. For E0’s field-coded adapter, pull the equality back along `periodicCodeDatum`. This yields the exact gap for the matching coded events. |
| Torus window events | [measurableSet_codeWindow](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalWindowLaw.lean#L49) · [sample_event_eq_iInter](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalWindowLaw.lean#L60) · [sample_full_iff_all_windows](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalWindowLaw.lean#L79) | The event identity transports through sampling, and full global mass is equivalent to full mass at every horizon for the stated model. The equivalence leaves the per-window estimate to prove. |
| Finite Gaussian certificates on the torus | [prefixCertificatePass](../../../B-Tier-Major-Major/StrongMeasuremanCertificateProbability.lean#L123) · [certificate_probability_lower_bound](../../../B-Tier-Major-Major/StrongMeasuremanCertificateProbability.lean#L164) · [fieldLaw](../../../B-Tier-Major-Major/StrongMeasuremanFixedLaw.lean#L61) | The certificate bound uses the Gaussian mass of the **union** of prefix tests times the tail factor `1 − omittedGradientTrace J / δ`, with `0 < δ < ∞` and truncated subtraction. To use it for node 08, prove that certified samples map into the selected section almost surely under synthesis. Then show the resulting bound exceeds `1 − ε` for a suitable list, prefix, threshold and budget. |
| Adjacent estimates | [nativeBudget_probability_of_certificates](../../../B-Tier-Major-Major/StrongMeasuremanCertificateProbability.lean#L177) · [T3_GGH_ALMOST_SURE_LIFT](../../../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean#L42) | The first bounds an all-cutoff **action** event after a soundness proof. The second controls the **regular-to-admitted** gap. Using either for E2 requires a comparison with the bounded chart section or the all-window event, respectively. |

**Whole-space handoff.** The three-dimensional register lists SM-R05 as a native bridge. For the selected ℝ³ model, discharge its global realization hypotheses or construct the exceptional set in node 07. Supply node 08 under the prescribed Schwartz law in either case. For other dimensions, record the witness model and domain-specific coverage estimate at their actual scope. [Whole-space register](../../../endpoints/STRONG_MEASUREMAN_THEOREMS.md#whole-space-companion)

## Acceptance at E3

Import E2 and E3 and assemble a case using the fields in declaration order. Here `hrestrict` comes from E1, `hcover` from 08 and `hgap` from 06 or 07. The common `hA` and `hs` come from E0. [WindowRoute](../../dependencies/MMWindowRoute.lean#L15) · [frontier_of_windows](../../dependencies/MMWindowRoute.lean#L22)

```lean
have route : WindowRoute μ M := ⟨W, c, hS, hrestrict, hcover, hgap⟩
exact frontier_of_windows μ M hA hs route
```

Build the two public modules from the configured `PriorityBase/CanonicalIdentities` package. When a physical case is added, also import its declarations in a fresh client and check that they fill these fields at the same law and trace. [E3 handoff](../../E3_WindowRoute/README.md)

```sh
lake --no-cache build +MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E2_WindowMass.MMWindowMass +MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E3_WindowRoute.MMWindowRoute
```
