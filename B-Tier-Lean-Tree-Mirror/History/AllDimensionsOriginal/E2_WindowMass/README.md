# E2 · Mass of all windows

For measurable sections, the all-window mass is the infimum over horizons of the supremum over finite budgets. The window route needs node 08 and either node 06 or node 07.

Public module [MMWindowMass.lean](MMWindowMass.lean) · Lean declaration [window_mass](../dependencies/MMWindowMass.lean)

[E2 B-Tier instructions and project endpoint index](B-Tier/INSTRUCTIONS.md)

## Local proof and handoff

1. Apply `window_mass μ W c hS` to E1’s sections. For each horizon `m` and tolerance `ε > 0`, bound the mass of one finite union of valid chart tests inside a section. Allow its budget to depend on both parameters. Deduce `hcover : ∀ m, (⨆ k, μ (finiteTraces W c m k)) = 1`. [Window-mass identity](../dependencies/MMWindowMass.lean)
2. In parallel, obtain `hgap : μ ((⋂ m, W.admitted m) ∖ M.admitted) = 0`. One way is to construct `R : W.Realization M.trace` and apply `null_gap_of_realization μ W M R`. Another is to place the difference inside one measurable null set for the fixed case and viscosity. The exact construction must satisfy the selected global witness bounds. [Window families and realization](../../B-Tier-Major-Major/StrongMeasuremanWindowCore.lean)
3. Hand E3 separate proofs of `hcover` and `hgap` for E1’s `W, c` and E0’s `μ, M`. Together they justify passing from full mass on all windows to full mass of the selected global trace image.

## B-Tier work index

| Paper node | Inputs | Work to do |
|---|---|---|
| [06 · Exact global realization](B-Tier/node_06_selected_global_realization.txt) | [00](../E0_Objects/B-Tier/node_00_common_objects.txt) + [05](../E1_Sections/B-Tier/node_05_horizon_restriction.txt) | Realize every compatible window family by a witness in the selected global space, preserving the original trace and meeting the half-line bounds. |
| [07 · Almost-sure global realization](B-Tier/node_07_almost_sure_realization.txt) | [01](../E0_Objects/B-Tier/node_01_fixed_gaussian.txt) + [04](../E1_Sections/B-Tier/node_04_finite_chart_sections.txt) + [05](../E1_Sections/B-Tier/node_05_horizon_restriction.txt) | Alternatively, for the fixed triple, construct a measurable null set outside which every all-window datum has a selected global witness with that trace. |
| [08 · Finite chart mass](B-Tier/node_08_finite_chart_mass.txt) | [01](../E0_Objects/B-Tier/node_01_fixed_gaussian.txt) + [04](../E1_Sections/B-Tier/node_04_finite_chart_sections.txt) | For each horizon and each ε > 0, exhibit a finite union of valid bounded charts with fixed-law mass greater than 1 − ε. Account for overlaps in the union. |

[All-dimensions assembly plan](../ASSEMBLY_PLAN.md) · [Seven-endpoint B-Tier index](../../B-Tier-Major-Major/README.md#seven-endpoint-spine) · [Dependency register](../../endpoints/MAJOR_MAJOR_SPINE.json)
