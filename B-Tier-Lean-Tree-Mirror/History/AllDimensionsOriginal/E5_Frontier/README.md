# E5 · Conditional assembly

The choice of route may vary with dimension, domain and viscosity. The law for a given dimension and domain is fixed across viscosities.

Public module [MMFrontier.lean](MMFrontier.lean) · Lean declaration [MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes](../dependencies/MMFrontier.lean)

## Assemble the family

Choose `D i` as the original data core for case `i` and `μ i` as its prescribed centered full-support Gaussian. Supply a measurable space and an `IsProbabilityMeasure` instance for each case. Define `M i ν` from the selected global witnesses at viscosity `ν`. Its trace returns the initial datum and its regular set expresses global regularity for the unforced NSE. This fixes what admission and soundness mean in both routes. [Model and frontier definitions](../dependencies/MMObjects.lean)

Collect three families of proofs on these exact objects. For every `i ν`, `hA i ν` gives measurability of the trace image, `hs i ν` gives its inclusion in the regular set, and `hr i ν` selects `Or.inl` with the E3 window proof or `Or.inr` with the E4 action proof. A proof for one domain or viscosity covers that case. The family must cover every case and positive viscosity. [E3 window route](../E3_WindowRoute/README.md) · [E4 action route](../E4_ActionRoute/README.md)

With the `StrongMeasureman.AllDimensions` namespace open, the result takes this form.

```lean
have frontier : FrontierSchema D μ M :=
  MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes D μ M hA hs hr
```

For E6, pass `frontier i ν`. It supplies measurable admission, soundness and probability one for the same model and law. A physical proof of node 16 still has to construct this family of inputs. [E6 consequences](../E6_Exceptions/README.md)

## B-Tier work index

[Node 16 assembly instructions and project endpoint index](B-Tier/INSTRUCTIONS.md)

| Paper node | Inputs | Work to do |
|---|---|---|
| [16 · All-dimensions frontier](B-Tier/node_16_frontier.txt) | [09](../E3_WindowRoute/B-Tier/node_09_window_assembly.txt) **or** [15](../E4_ActionRoute/B-Tier/node_15_physical_assembly.txt) | Instantiate the prescribed law and selected GGH model for each dimension and domain. For each positive viscosity, supply measurable admission, soundness and one completed route. |

[All-dimensions assembly plan](../ASSEMBLY_PLAN.md) · [Seven-endpoint B-Tier index](../../B-Tier-Major-Major/README.md#seven-endpoint-spine) · [Dependency register](../../endpoints/MAJOR_MAJOR_SPINE.json)
