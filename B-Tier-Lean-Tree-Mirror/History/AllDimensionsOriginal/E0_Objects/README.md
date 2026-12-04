# E0 · Shared objects

Both routes use the same selected trace and the same law. The common mass-transfer lemma also requires a full-mass set whose gap with the target admission event is null.

Public module [MMObjects.lean](MMObjects.lean) · Lean declaration [full_of_null_gap](../dependencies/MMObjects.lean)

[E0 B-Tier instructions and project endpoint index](B-Tier/INSTRUCTIONS.md)

## Local proof and handoff

1. For a fixed case `i = (d, Ω)`, instantiate the measurable data space `D i` and probability law `μ i`. Record its covariance and support theorem. The periodic 3D specialization supplies `fieldLaw_fourier_covariance` and `fieldLaw_support`. [Fixed torus law](../../B-Tier-Major-Major/StrongMeasuremanFixedLaw.lean) · [Full support](../../B-Tier-Major-Major/StrongMeasuremanFullSupport.lean)
2. At each positive viscosity, instantiate `M : Model (D i)` with the selected global witnesses, their initial trace and the ordinary regularity event. Prove `hA : MeasurableSet M.admitted` in the chosen measurable space and `hs : M.admitted ⊆ M.regular`. If using a null-measurability result, identify the completed space in which it gives `hA`. [Model and admission](../dependencies/MMObjects.lean) · [Trace-image measurability](../../B-Tier-Major-Major/StrongMeasuremanTraceMeasurability.lean)
3. Pass the same `μ i`, `M`, `hA` and `hs` to E3 and E4. Each route instantiates `full_of_null_gap (μ i) hfull hgap` with its own full-mass set and null-gap proof.

## B-Tier work index

| Paper node | Inputs | Work to do |
|---|---|---|
| [00 · Common objects](B-Tier/node_00_common_objects.txt) | None | Specify the finite-window and selected global witnesses, their admission bounds, and the original initial-trace map used by both routes. |
| [01 · Fixed Gaussian law](B-Tier/node_01_fixed_gaussian.txt) | [00](B-Tier/node_00_common_objects.txt) | Construct the prescribed centered, full-support Gaussian on each data space. Fix the law for the dimension and domain across all viscosities, horizons and budgets. |
| [03 · Exact, sound readout](B-Tier/node_03_exact_sound_readout.txt) | [00](B-Tier/node_00_common_objects.txt) | Identify each admitted trace with the original datum of an ordinary unforced NSE solution. Establish soundness with the prescribed pressure normalization. |

## Companion packets

- [02 · Stokes coordinates](B-Tier/node_02_stokes_coordinates.txt) — Supply domain coordinates for the window-surjectivity and tangent-fibre questions.
- [11 · Smooth tangent Lie fibres](B-Tier/node_11_smooth_tangent_lie_fibres.txt) — Study the geometry of the smooth tangent fibres.

[All-dimensions assembly plan](../ASSEMBLY_PLAN.md) · [Seven-endpoint B-Tier index](../../B-Tier-Major-Major/README.md#seven-endpoint-spine) · [Dependency register](../../endpoints/MAJOR_MAJOR_SPINE.json)
