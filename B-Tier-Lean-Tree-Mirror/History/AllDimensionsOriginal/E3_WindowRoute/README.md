# E3 · Window route

This route supplies `WindowRoute` for one dimension, domain and viscosity. The finite budget may depend on the horizon and tolerance.

Public module [MMWindowRoute.lean](MMWindowRoute.lean) · Lean declaration [frontier_of_windows](../dependencies/MMWindowRoute.lean)

[E3 B-Tier instructions and project endpoint index](B-Tier/INSTRUCTIONS.md)

## Local proof and handoff

1. For one case and viscosity, assemble `hw : WindowRoute μ M` as `⟨W, c, hS, hrestrict, hcover, hgap⟩`. Use the measurable sections and global restriction from E1, then the per-window coverage and realization gap from E2. [WindowRoute fields](../dependencies/MMWindowRoute.lean)
2. With the probability instance for `μ`, check `frontier_of_windows μ M hA hs hw : FrontierAt μ M` using E0’s measurability and soundness proofs. Its third conclusion is `μ M.admitted = 1` for the original-trace event.
3. For each triple proved this way, give E5 `Or.inl hw` at its route-choice argument and supply `hA` and `hs` alongside it. E5 can use the action route for other triples. [Family assembly](../dependencies/MMFrontier.lean)

## B-Tier work index

| Paper node | Inputs | Work to do |
|---|---|---|
| [09 · Window assembly](B-Tier/node_09_window_assembly.txt) | [03](../E0_Objects/B-Tier/node_03_exact_sound_readout.txt) + [04](../E1_Sections/B-Tier/node_04_finite_chart_sections.txt) + [05](../E1_Sections/B-Tier/node_05_horizon_restriction.txt) + [06](../E2_WindowMass/B-Tier/node_06_selected_global_realization.txt) + [08](../E2_WindowMass/B-Tier/node_08_finite_chart_mass.txt) **or** [03](../E0_Objects/B-Tier/node_03_exact_sound_readout.txt) + [04](../E1_Sections/B-Tier/node_04_finite_chart_sections.txt) + [05](../E1_Sections/B-Tier/node_05_horizon_restriction.txt) + [07](../E2_WindowMass/B-Tier/node_07_almost_sure_realization.txt) + [08](../E2_WindowMass/B-Tier/node_08_finite_chart_mass.txt) | Combine finite-window coverage with exact or almost-sure realization. Use measurable global admission and sound readout to establish the frontier for this triple. |

[All-dimensions assembly plan](../ASSEMBLY_PLAN.md) · [Seven-endpoint B-Tier index](../../B-Tier-Major-Major/README.md#seven-endpoint-spine) · [Dependency register](../../endpoints/MAJOR_MAJOR_SPINE.json)
