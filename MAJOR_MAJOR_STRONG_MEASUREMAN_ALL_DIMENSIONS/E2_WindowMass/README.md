# E2 · Mass of all windows

For measurable sections, the all-window mass is the infimum over horizons of the supremum over finite budgets. The window route needs node 08 and either node 06 or node 07.

Public module [MMWindowMass.lean](MMWindowMass.lean) · Lean declaration [window_mass](../dependencies/MMWindowMass.lean)

## B-Tier work index

| Paper node | Inputs | Work to do |
|---|---|---|
| [06 · Exact global realization](../../B-Tier-Major-Major/stage_2/node_06_selected_global_realization.txt) | [00](../../B-Tier-Major-Major/stage_0/node_00_common_objects.txt) + [05](../../B-Tier-Major-Major/stage_1/node_05_horizon_restriction.txt) | Realize every compatible window family by a witness in the selected global space, preserving the original trace and meeting the half-line bounds. |
| [07 · Almost-sure global realization](../../B-Tier-Major-Major/stage_2/node_07_almost_sure_realization.txt) | [01](../../B-Tier-Major-Major/stage_1/node_01_fixed_gaussian.txt) + [04](../../B-Tier-Major-Major/stage_1/node_04_finite_chart_sections.txt) + [05](../../B-Tier-Major-Major/stage_1/node_05_horizon_restriction.txt) | Alternatively, for the fixed triple, construct a measurable null set outside which every all-window datum has a selected global witness with that trace. |
| [08 · Finite chart mass](../../B-Tier-Major-Major/stage_2/node_08_finite_chart_mass.txt) | [01](../../B-Tier-Major-Major/stage_1/node_01_fixed_gaussian.txt) + [04](../../B-Tier-Major-Major/stage_1/node_04_finite_chart_sections.txt) | For each horizon and each ε > 0, exhibit a finite union of valid bounded charts with fixed-law mass greater than 1 − ε. Account for overlaps in the union. |

[Seven-endpoint B-Tier index](../../B-Tier-Major-Major/README.md#seven-endpoint-spine) · [Dependency register](../../endpoints/MAJOR_MAJOR_SPINE.json)
