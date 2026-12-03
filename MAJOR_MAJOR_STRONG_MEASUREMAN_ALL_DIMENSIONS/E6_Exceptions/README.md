# E6 · Consequence

The exceptional sets may depend on viscosity. The packet’s further meagreness claim for breakdown requires a lower-semicontinuous lifespan, the stated characterization of global regularity, and full support.

Public module [MMExceptions.lean](MMExceptions.lean) · Lean declaration [sparse_exceptions](../dependencies/MMExceptions.lean)

The proof of both nullities uses the project’s null ideal and the original witness readout. It compiles with Lean alone and has no axiom dependencies. The public theorem applies it to the supplied probability measure and still loads 1,431 Mathlib modules. E5 supplies a frontier in the assembled theorem. [Native proof](TraceExceptions.lean) · [Measure specialization](../dependencies/MMExceptions.lean)

## Extract both null sets

Take the `FrontierSchema D μ M` from E5 and specialize it to a case `i` and positive viscosity `ν`. With the `StrongMeasureman.AllDimensions` namespace open, apply the consequence to that frontier.

```lean
obtain ⟨hBreak, hLiftGap⟩ :=
  sparse_exceptions (μ i) (M i ν) (frontier i ν)
```

Here `hBreak` says the complement of the regular set is null. `hLiftGap` says the regular data outside the selected trace image have measure zero. The proof uses measurability and full mass of the trace image to make its complement null. Soundness puts breakdown in that complement, and the lift gap lies there by definition. Report the two equalities with the same case, viscosity and law. A null exceptional set can still contain individual data. [E5 frontier](../E5_Frontier/README.md) · [Proof of the two nullities](../dependencies/MMExceptions.lean)

For the optional topological conclusion, write breakdown as the countable union of the finite-lifespan sets `{a | T*(a) ≤ m}` for positive integer horizons. Lower semicontinuity makes each set closed, and full support gives every nonempty open set positive measure. Each closed null set therefore has empty interior, so their union is meagre. This argument concerns breakdown alone.

## B-Tier work index

[Node 17 assembly instructions, companion tasks and project endpoint index](B-Tier/INSTRUCTIONS.md)

| Paper node | Inputs | Work to do |
|---|---|---|
| [17 · Sparse exceptions](B-Tier/node_17_sparse_exceptions.txt) | [16](../E5_Frontier/B-Tier/node_16_frontier.txt) | Apply the frontier at the chosen viscosity to deduce that the breakdown set and the regular-but-unadmitted set each have measure zero. |

## Companion packets

- [19 · Universal constructive admission](B-Tier/node_19_universal_constructive_admission.txt) — Independent question about admission of every datum.
- [20 · Heisenberg–Ehrenfest witness](B-Tier/node_20_heisenberg–ehrenfest_witness.txt) — Independent question about the existence of an exceptional witness.

[All-dimensions assembly plan](../ASSEMBLY_PLAN.md) · [Seven-endpoint B-Tier index](../../B-Tier-Major-Major/README.md#seven-endpoint-spine) · [Dependency register](../../endpoints/MAJOR_MAJOR_SPINE.json)
