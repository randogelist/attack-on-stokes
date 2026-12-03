# E3 · B-Tier instructions for window assembly

Node 09 turns full coverage on every finite window and realization up to a null set into full mass for the selected global trace event. Work at one fixed dimension, domain and positive viscosity. The deliverables are `hw : WindowRoute μ M` for E5 and `frontier_of_windows μ M hA hs hw : FrontierAt μ M` for this case. [Node 09 paper packet](node_09_window_assembly.txt) · [E3 public module](../MMWindowRoute.lean)

## Assemble node 09

| Source | Input to collect | Check before using it |
|---|---|---|
| [E0 · original readout, node 03](../../E0_Objects/B-Tier/INSTRUCTIONS.md) | Fix the prescribed probability law `μ` and selected model `M`. Supply `hA : MeasurableSet M.admitted` and `hs : M.admitted ⊆ M.regular`. | Admission is the image of the selected global witnesses at their original initial data. Use the same measurable space, including any completion, throughout. |
| [E1 · finite sections and shortening, nodes 04–05](../../E1_Sections/B-Tier/INSTRUCTIONS.md) | Take `W`, `c : Cost W`, `hS : ∀ m k, MeasurableSet (finiteTraces W c m k)` and `hrestrict : M.admitted ⊆ ⋂ m, W.admitted m`. | The bounded sections exhaust each window. Shortening preserves the original trace, and a global witness restricts to every window. |
| [E2 · chart coverage, node 08](../../E2_WindowMass/B-Tier/node_08_finite_chart_mass.txt) | Supply `hcover : ∀ m, (⨆ k, μ (finiteTraces W c m k)) = 1`. | For each horizon and each positive tolerance, the mass estimate must be for the selected sections with E1’s cost under E0’s law. The budget can depend on both parameters. |
| [06 · Exact realization](../../E2_WindowMass/B-Tier/node_06_selected_global_realization.txt) **or** [07 · Almost-sure realization](../../E2_WindowMass/B-Tier/node_07_almost_sure_realization.txt) | Supply `hgap : μ ((⋂ m, W.admitted m) ∖ M.admitted) = 0`. | For 06 use a realization in the selected global model. For 07 show every all-window datum outside a single null set for this triple has such a witness. Either route suffices. |

1. **Check the failure-mass identity.** Write `G = ⋂ m, W.admitted m` and `A = M.admitted`. From `hrestrict`, the complement of `A` is the disjoint union of the complement of `G` and `G ∖ A`. The finite-section measurability and exhaustion give measurable windows and hence measurable `G`. Add their masses under the probability law and substitute the window-mass theorem to obtain the paper identity below. The first term measures missing finite-window coverage, the second failure to realize an all-window datum. [Window-mass theorem](../../dependencies/MMWindowMass.lean#L18)

   `1 − μ A = (1 − infₘ supₖ μ (finiteTraces W c m k)) + μ (G ∖ A)`

2. **Close both terms.** Node 08 sets the inner supremum to one for every horizon. Keeping the infimum over horizons outside that supremum gives `μ G = 1`. With `hgap`, E0’s mass-transfer theorem gives `μ A = 1`. Together with `hA` and `hs` this is precisely the three-part frontier at the fixed triple. [full_of_null_gap](../../dependencies/MMObjects.lean#L31) · [FrontierAt](../../dependencies/MMObjects.lean#L27)

3. **Pass the route to E5.** Keep the assembled route as well as the frontier it proves. With E3 and E5 imported and the endpoint namespace open, the following terms have the types E3 and E5 consume. At family level, supply the window alternative for each triple where this argument was completed. An action proof can fill another triple. The law for each dimension and domain stays fixed across viscosities. [E5 family assembly](../../E5_Frontier/README.md)

   ```lean
   have hw : WindowRoute μ M := ⟨W, c, hS, hrestrict, hcover, hgap⟩
   have hf : FrontierAt μ M := frontier_of_windows μ M hA hs hw
   have hr : WindowRoute μ M ∨ ActionRoute μ M := Or.inl hw
   ```

If the window route is available for every case and viscosity as `windows i ν`, the complete E5 application takes this form.

```lean
MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes D μ M hA hs
  (fun i ν => Or.inl (windows i ν))
```

## Project endpoint index

| Use in E3 | Project declarations | What they supply |
|---|---|---|
| Compute the all-window mass | [finiteTraces_exhaust](../../dependencies/MMSections.lean#L21) · [admitted_antitone](../../../B-Tier-Major-Major/StrongMeasuremanWindowSets.lean#L22) · [window_mass](../../dependencies/MMWindowMass.lean#L18) | Increasing budgets exhaust each window and decreasing windows determine the intersection mass. Node 08 supplies the numerical value of each supremum. |
| Discharge the realization gap | [Realization](../../../B-Tier-Major-Major/StrongMeasuremanWindowCore.lean#L78) · [null_gap_of_realization](../../dependencies/MMWindowMass.lean#L33) | A witness of type `W.Realization M.trace` gives the null gap immediately. For the weaker alternative, use node 07’s null-set inclusion with `measure_mono_null`. |
| Assemble the pointwise and family results | [WindowRoute](../../dependencies/MMWindowRoute.lean#L15) · [frontier_of_windows](../../dependencies/MMWindowRoute.lean#L22) · [MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes](../../dependencies/MMFrontier.lean#L24) | E3 consumes six constructor arguments in the order shown above. E5 accepts the disjunction of routes for each case and viscosity, together with the common measurability and soundness proofs. |
| Unit three-torus | [range_trace_eq_iInter](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalFamily.lean#L202) · [sample_event_eq_iInter](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalWindowLaw.lean#L60) · [sample_full_iff_all_windows](../../../B-Tier-Major-Major/StrongMeasuremanPhysicalWindowLaw.lean#L79) · [measurableSet_admitted](../../../B-Tier-Major-Major/StrongMeasuremanRegisteredTorus.lean#L27) | The selected physical family has exact realization. The sampled admission event is the intersection of its sampled windows. After matching E0’s datum and E1’s sections, the finite-window coverage estimate is the substantive remaining E3 input. |
| Whole space and further dimensions | [Three-dimensional domain register](../../../endpoints/STRONG_MEASUREMAN_THEOREMS.md#whole-space-companion) · [Dimensional bridge graph](../../../endpoints/DIMENSIONAL_BRIDGE_GRAPH.md) | On ℝ³, SM-R05 is a bridge for exact realization. Supply its native hypotheses or a node 07 null-gap proof, along with physical section coverage under the chosen Schwartz law. Record any other dimension at the scope of its own model and estimates. |

## Check the failure identity in Lean

With `MeasureTheory` and `Set` open, this calculation works before either loss term is known to vanish. For node 09, specialize `A` to `M.admitted` and `G` to the intersection of admitted windows, then rewrite `μ G` using `window_mass μ W c hS`.

```lean
example {D : Type*} [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
    {A G : Set D} (hA : MeasurableSet A) (hG : MeasurableSet G) (hAG : A ⊆ G) :
    1 - μ A = (1 - μ G) + μ (G \ A) := by
  have heq : Aᶜ = Gᶜ ∪ (G \ A) := by
    ext x
    change (x ∉ A) ↔ (x ∉ G ∨ (x ∈ G ∧ x ∉ A))
    by_cases hx : x ∈ G
    · simp [hx]
    · simp [hx, mt (@hAG x) hx]
  have hd : Disjoint Gᶜ (G \ A) := by
    exact Set.disjoint_left.mpr fun _ hg hga => hg hga.1
  rw [← prob_compl_eq_one_sub hA, ← prob_compl_eq_one_sub hG, heq, measure_union hd (hG.diff hA)]
```

**Acceptance.** From the configured `PriorityBase/CanonicalIdentities` package, build the public E3 and E5 modules. In a separate client, check the constructor and the two uses of `hw` above. For a physical specialization, import its proofs of `hcover` and `hgap` and verify their types against the *same* `μ`, `M`, `W` and `c` supplied to E3. [All-dimensions assembly plan](../../ASSEMBLY_PLAN.md)

```sh
lake --no-cache build +MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E3_WindowRoute.MMWindowRoute +MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E5_Frontier.MMFrontier
```
