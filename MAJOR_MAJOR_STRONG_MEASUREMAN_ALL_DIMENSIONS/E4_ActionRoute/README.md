# E4 · Action route

This route supplies `ActionRoute` for one dimension, domain and viscosity. The direct lift in node 14 allows the action route to proceed independently of the window route.

Public module [MMActionRoute.lean](MMActionRoute.lean) · Lean declaration [frontier_of_actions](../dependencies/MMActionRoute.lean)

[E4 B-Tier instructions and project endpoint index](B-Tier/INSTRUCTIONS.md)

## Assemble the action proof

For a fixed `μ` and `M`, index the physical tests by `m` and their cutoffs by `n`. For deterministic tests, let `m` represent horizon `m + 1` so they cover every finite lifespan. The strict restart on the periodic three-torus instead allows the same datum-dependent test at every `m`. Prove its measurability after substituting the restart time.

With the `StrongMeasureman.AllDimensions` namespace open, the fields assemble in declaration order.

```lean
have route : ActionRoute μ M := ⟨B, hB, hbreak, hescape, htight, hlift⟩
exact frontier_of_actions μ M hA hs route
```

- For each `m`, write `Kₘ(a) = supₙ B m n a`. Supply measurability of every cutoff in `hB`. Use `hbreak` to cover every irregular datum by some event `Kₘ = ∞`. For `hescape`, prove that whenever this physical supremum is infinite, the entire cutoff sequence eventually exceeds each finite threshold. This step requires the escape estimate for the actual cutoffs.
- In `htight`, choose one strictly increasing subsequence per test **before** choosing ε. For every ε > 0, give a threshold whose exceedance probability is at most ε for all sufficiently late terms of that subsequence. Escape and tightness then give a null infinite-budget event for each test. Their countable union covers breakdown. [Fixed-law subsequence criterion](../../B-Tier-Major-Major/StrongMeasuremanFiniteSections.lean)
- Use the selected witness trace image for `M.admitted`. The separate input `hlift` shows that regular data missing from that image have measure zero under the same law. With measurable admission `hA`, soundness `hs` and a probability law, the result is `FrontierAt μ M`. Give E5 the `route` itself for its action alternative. [E5 assembly](../E5_Frontier/README.md)

## B-Tier work index

| Paper node | Inputs | Work to do |
|---|---|---|
| [12 · Physical cutoff criterion](B-Tier/node_12_physical_cutoff_criterion.txt) | [00](../E0_Objects/B-Tier/node_00_common_objects.txt) | Construct measurable cutoff actions that detect finite lifespan and prove eventual escape on the breakdown event. Justify measurability if the horizon depends on the datum. |
| [13 · Fixed-law action estimate](B-Tier/node_13_fixed_law_action_estimate.txt) | [01](../E0_Objects/B-Tier/node_01_fixed_gaussian.txt) + [12](B-Tier/node_12_physical_cutoff_criterion.txt) | For each required horizon, find one increasing cutoff subsequence whose late-cutoff tails tend to zero as the threshold increases, under the prescribed law. |
| [14 · Global regular-trace lift](B-Tier/node_14_global_regular_trace_lift.txt) | [01](../E0_Objects/B-Tier/node_01_fixed_gaussian.txt) + [03](../E0_Objects/B-Tier/node_03_exact_sound_readout.txt) **or** [01](../E0_Objects/B-Tier/node_01_fixed_gaussian.txt) + [03](../E0_Objects/B-Tier/node_03_exact_sound_readout.txt) + [05](../E1_Sections/B-Tier/node_05_horizon_restriction.txt) + [06](../E2_WindowMass/B-Tier/node_06_selected_global_realization.txt) + [10](B-Tier/node_10_regular_data_on_a_window.txt) | Lift almost every regular datum to a selected global witness with exactly that initial trace. Use a direct lift or realize compatible regular window lifts. |
| [15 · Action assembly](B-Tier/node_15_physical_assembly.txt) | [03](../E0_Objects/B-Tier/node_03_exact_sound_readout.txt) + [12](B-Tier/node_12_physical_cutoff_criterion.txt) + [13](B-Tier/node_13_fixed_law_action_estimate.txt) + [14](B-Tier/node_14_global_regular_trace_lift.txt) | Combine detection, escape and tightness to show breakdown is null. Use the regular-trace lift to obtain full mass for the measurable, sound admission event. |

## Companion packets

- [10 · Regular data on a window](B-Tier/node_10_regular_data_on_a_window.txt) — Supports the window-based alternative in node 14.
- [18 · Directed transfer](B-Tier/node_18_directed_transfer.txt) — Optional route for transferring a fixed-law estimate between domains.

[All-dimensions assembly plan](../ASSEMBLY_PLAN.md) · [Seven-endpoint B-Tier index](../../B-Tier-Major-Major/README.md#seven-endpoint-spine) · [Dependency register](../../endpoints/MAJOR_MAJOR_SPINE.json)
