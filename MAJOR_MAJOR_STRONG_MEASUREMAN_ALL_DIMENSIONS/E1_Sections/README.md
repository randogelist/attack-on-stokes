# E1 · Finite sections

The abstract exhaustion holds for any finite witness cost. The physical application must identify the cost and prove section measurability.

Public module [MMSections.lean](MMSections.lean) · Lean declaration [finiteTraces_exhaust](../dependencies/MMSections.lean)

The least-cost witness and the full interval of successful budgets now build with the pinned Lean distribution alone. The public set-valued interface preserves membership, inclusion, intersection, union and difference. It loads 144 Mathlib modules, down from 218 after removing the complete Boolean algebra import. The first native least-cost proof reduced the earlier count from 1,431 to 218. [Native proof](FiniteTraceCore.lean) · [Window sets](../../B-Tier-Major-Major/StrongMeasuremanWindowSets.lean)

Any cofinal collection of budgets exhausts the admitted event, and any cofinal collection of horizons recovers the global trace image. The witness proofs also allow repeated horizons and budgets. [Budget exhaustion](../dependencies/MMSections.lean) · [Global traces](../../B-Tier-Major-Major/StrongMeasuremanWindowSets.lean)

The remaining interface uses Mathlib’s set order for inferred monotonicity and its indexed union for rewriting. The client check also exercises set field notation and mixed set operations. [Compatibility check](../../ci/FiniteTraceClient.lean)

[E1 B-Tier instructions and project endpoint index](B-Tier/INSTRUCTIONS.md)

## Local proof and handoff

1. Instantiate `W : Windows D` for the chosen case and viscosity. Prove `W.shorten` by restricting each longer witness to a valid shorter witness with the same initial trace, then use `W.admitted_antitone`. Separately restrict the selected global witnesses to obtain `M.admitted ⊆ ⋂ m, W.admitted m`. [Window restrictions](../../B-Tier-Major-Major/StrongMeasuremanWindowCore.lean) · [Admitted events](../../B-Tier-Major-Major/StrongMeasuremanWindowSets.lean)
2. Define `c : Cost W` as the first permissible budget index. At Lean indices `m, k`, identify `finiteTraces W c m k` with the native section at horizon `m + 1` and paper budget `k + 2`. Supply `hS : ∀ m k, MeasurableSet (finiteTraces W c m k)` for that same cost. [Finite trace sections](../dependencies/MMSections.lean)
3. Give E2 `W`, `c`, `hS` and `finiteTraces_exhaust W c` for every horizon. Give E3 the global restriction inclusion from step 1.

## B-Tier work index

| Paper node | Inputs | Work to do |
|---|---|---|
| [04 · Finite chart sections](B-Tier/node_04_finite_chart_sections.txt) | [00](../E0_Objects/B-Tier/node_00_common_objects.txt) | Match the finite budget to chart size and strict margin. Prove that the measurable finite-budget trace sets increase to the whole admitted window. |
| [05 · Horizon restriction](B-Tier/node_05_horizon_restriction.txt) | [00](../E0_Objects/B-Tier/node_00_common_objects.txt) | Shorten each witness while preserving its original trace. Deduce nesting of the admitted windows and restriction of every selected global witness to every window. |

[All-dimensions assembly plan](../ASSEMBLY_PLAN.md) · [Seven-endpoint B-Tier index](../../B-Tier-Major-Major/README.md#seven-endpoint-spine) · [Dependency register](../../endpoints/MAJOR_MAJOR_SPINE.json)
