# MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS

B-Tier paper proposals · 21 nodes · 7 stages · Frontier open

Use node 00 to fix the witness model. On the torus, develop 13 and 14 in parallel and combine at 15. For the window route, develop 08 alongside 06 or 07 and combine at 09. Either route feeds 16 for each dimension, domain and viscosity.

Inputs joined by + are jointly required. OR separates sufficient routes. Stage numbers are a possible order of work. Open nodes can be drafted conditionally. Source links identify published starting points at the same snapshot as the parent plan.

| Stage | Node | Inputs | Proposed status |
|---|---|---|---|
| 0 | [00 · Common objects](stage_0/node_00_common_objects.txt) | None | definition required |
| 1 | [01 · Fixed Gaussian](stage_1/node_01_fixed_gaussian.txt) | 00 | construction |
| 1 | [02 · Stokes coordinates](stage_1/node_02_stokes_coordinates.txt) | 00 | domain realization |
| 1 | [03 · Exact sound readout](stage_1/node_03_exact_sound_readout.txt) | 00 | domain realization |
| 1 | [04 · Finite chart sections](stage_1/node_04_finite_chart_sections.txt) | 00 | conditional identity |
| 1 | [05 · Horizon restriction](stage_1/node_05_horizon_restriction.txt) | 00 | domain realization |
| 1 | [12 · Physical cutoff criterion](stage_1/node_12_physical_cutoff_criterion.txt) | 00 | domain realization |
| 1 | [19 · Universal constructive admission](stage_1/node_19_universal_constructive_admission.txt) | 00 | independent conjecture |
| 2 | [06 · Selected global realization](stage_2/node_06_selected_global_realization.txt) | (00 + 05) | open structural input |
| 2 | [07 · Almost-sure realization](stage_2/node_07_almost_sure_realization.txt) | (01 + 04 + 05) | open alternative |
| 2 | [08 · Finite chart mass](stage_2/node_08_finite_chart_mass.txt) | (01 + 04) | open probability input |
| 2 | [10 · Regular data on a window](stage_2/node_10_regular_data_on_a_window.txt) | (02 + 03) | stronger structural input |
| 2 | [11 · Smooth tangent Lie fibres](stage_2/node_11_smooth_tangent_lie_fibres.txt) | (02 + 03) | companion theorem |
| 2 | [13 · Fixed-law action estimate](stage_2/node_13_fixed_law_action_estimate.txt) | (01 + 12) | open probability input |
| 2 | [18 · Directed transfer](stage_2/node_18_directed_transfer.txt) | (01 + 12) | optional open route |
| 2 | [20 · Heisenberg–Ehrenfest witness](stage_2/node_20_heisenberg–ehrenfest_witness.txt) | (00 + 12) | independent obstruction |
| 3 | [09 · Window assembly](stage_3/node_09_window_assembly.txt) | (03 + 04 + 05 + 06 + 08) OR (03 + 04 + 05 + 07 + 08) | conditional deduction |
| 3 | [14 · Global regular-trace lift](stage_3/node_14_global_regular_trace_lift.txt) | (01 + 03) OR (01 + 03 + 05 + 06 + 10) | open lift input |
| 4 | [15 · Physical assembly](stage_4/node_15_physical_assembly.txt) | (03 + 12 + 13 + 14) | conditional deduction |
| 5 | [16 · Frontier](stage_5/node_16_frontier.txt) | 09 OR 15 | open goal |
| 6 | [17 · Sparse exceptions](stage_6/node_17_sparse_exceptions.txt) | 16 | conditional consequence |

## Lean prerequisites · 7 uncompiled candidates

One source file per stage. These conditional deductions use the namespace `StrongMeasureman.AllDimensions`. The frozen endpoint remains open. No build target, worker assignment or verification status is added.

| Stage | Paper nodes | Candidate declaration | Role |
|---|---|---|---|
| 0 | 00 | [`full_of_null_gap`](stage_0/MMObjects.lean) | Transfer full mass across a null gap. |
| 1 | 04–05 | [`finiteTraces_exhaust`](stage_1/MMSections.lean) | Exhaust each trace image by increasing witness budgets. |
| 2 | 06–08 | [`window_mass`](stage_2/MMWindowMass.lean) | Compute the infimum of window masses and the supremum over budgets. Exact realization gives a null gap. |
| 3 | 09 | [`frontier_of_windows`](stage_3/MMWindowRoute.lean) | Combine coverage and almost-sure realization. |
| 4 | 12–15 | [`frontier_of_actions`](stage_4/MMActionRoute.lean) | Combine cutoff escape, subsequence tightness and the regular-trace lift. |
| 5 | 16 | [`MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes`](stage_5/MMFrontier.lean) | Allow either route for each dimension, domain and viscosity. |
| 6 | 17 | [`sparse_exceptions`](stage_6/MMExceptions.lean) | Deduce separate null sets for breakdown and the lift gap. |

The window branch follows **0 → 1 → 2 → 3** and reuses [StrongMeasuremanWindows](StrongMeasuremanWindows.lean). The independent action branch follows **0 → 4** and reuses [StrongMeasuremanFiniteSections](StrongMeasuremanFiniteSections.lean). Both feed **5 → 6**. Stage 5 imports both branches but needs evidence for only one per parameter triple. For future compilation, the module root is this directory. The window branch also needs the existing Spine imports.

### Outstanding mathematical inputs

- Instantiate the abstract data types with the prescribed solenoidal cores and one centered full-support Gaussian per dimension and domain. The law has no viscosity argument. Use the completed measurable space when necessary.
- Identify the selected global witness, original trace and ordinary unforced regularity set. Supply trace measurability and soundness.
- For the window branch, match witness cost to the strict chart budget. Prove section measurability, restriction, coverage and a null realization gap.
- For the action branch, identify the native cutoff actions. Prove measurability, detection of breakdown, escape, tightness and the null lift gap.

The Hilbert and Lie structure, domain transfer, universal admission and physical obstruction retain their separate paper nodes. No claim of a common conull set across viscosities is made.
