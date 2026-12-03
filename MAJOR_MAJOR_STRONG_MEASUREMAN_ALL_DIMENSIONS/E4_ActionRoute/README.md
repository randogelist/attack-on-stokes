# E4 · Action route

This route supplies `ActionRoute` for one dimension, domain and viscosity. The direct lift in node 14 allows the action route to proceed independently of the window route.

Public module [MMActionRoute.lean](MMActionRoute.lean) · Lean declaration [frontier_of_actions](../dependencies/MMActionRoute.lean)

## B-Tier work index

| Paper node | Inputs | Work to do |
|---|---|---|
| [12 · Physical cutoff criterion](../../B-Tier-Major-Major/stage_1/node_12_physical_cutoff_criterion.txt) | [00](../../B-Tier-Major-Major/stage_0/node_00_common_objects.txt) | Construct measurable cutoff actions that detect finite lifespan and prove eventual escape on the breakdown event. Justify measurability if the horizon depends on the datum. |
| [13 · Fixed-law action estimate](../../B-Tier-Major-Major/stage_2/node_13_fixed_law_action_estimate.txt) | [01](../../B-Tier-Major-Major/stage_1/node_01_fixed_gaussian.txt) + [12](../../B-Tier-Major-Major/stage_1/node_12_physical_cutoff_criterion.txt) | For each required horizon, find one increasing cutoff subsequence whose late-cutoff tails tend to zero as the threshold increases, under the prescribed law. |
| [14 · Global regular-trace lift](../../B-Tier-Major-Major/stage_3/node_14_global_regular_trace_lift.txt) | [01](../../B-Tier-Major-Major/stage_1/node_01_fixed_gaussian.txt) + [03](../../B-Tier-Major-Major/stage_1/node_03_exact_sound_readout.txt) **or** [01](../../B-Tier-Major-Major/stage_1/node_01_fixed_gaussian.txt) + [03](../../B-Tier-Major-Major/stage_1/node_03_exact_sound_readout.txt) + [05](../../B-Tier-Major-Major/stage_1/node_05_horizon_restriction.txt) + [06](../../B-Tier-Major-Major/stage_2/node_06_selected_global_realization.txt) + [10](../../B-Tier-Major-Major/stage_2/node_10_regular_data_on_a_window.txt) | Lift almost every regular datum to a selected global witness with exactly that initial trace. Use a direct lift or realize compatible regular window lifts. |
| [15 · Action assembly](../../B-Tier-Major-Major/stage_4/node_15_physical_assembly.txt) | [03](../../B-Tier-Major-Major/stage_1/node_03_exact_sound_readout.txt) + [12](../../B-Tier-Major-Major/stage_1/node_12_physical_cutoff_criterion.txt) + [13](../../B-Tier-Major-Major/stage_2/node_13_fixed_law_action_estimate.txt) + [14](../../B-Tier-Major-Major/stage_3/node_14_global_regular_trace_lift.txt) | Combine detection, escape and tightness to show breakdown is null. Use the regular-trace lift to obtain full mass for the measurable, sound admission event. |

[Seven-endpoint B-Tier index](../../B-Tier-Major-Major/README.md#seven-endpoint-spine) · [Dependency register](../../endpoints/MAJOR_MAJOR_SPINE.json)
