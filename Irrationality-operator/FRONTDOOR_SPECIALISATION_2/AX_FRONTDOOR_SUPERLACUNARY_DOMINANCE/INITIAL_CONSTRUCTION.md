# AX05 initial native-endpoint construction

Status: **PREPARED_UNCOMPILED**. This records the source implementation
following the existing B-Tier derivation; no native work pass is asserted.

Inspected base: `6289f5077bdc1d43fd2ecfc10e1ad110c8a126da`.
Retained workflow provider: `286f544daf68c3dbb0aba5f3493f105d92157d78`.

Public module:
`FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.SUB_PACKAGE_MAIN`.

Public declaration:
`NumberTheory.FrontdoorSpecialisation2.ax05_native :
AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE`.

| Local module | Project-native proof dependencies | Output |
| --- | --- | --- |
| supplication_01/MaximalCode_uncompiled.lean | Frontdoor.CubicGrowthEdge.cubic_cutoff; alphabet_ge_two_of_cutoff; weight_pos_of_cutoff | admissible maximal code; all-index weight positivity |
| supplication_02/InteriorWeightLower_uncompiled.lean | Frontdoor.EventualClippingEdge.eventual_weight_eq_ceil | eventual power lower bound |
| supplication_03/SuperlacunaryGrowth_uncompiled.lean | denom_cast; denom_cast_positive; exponent_pos; supplications 01–02; pinned real-power and geometric limit lemmas | exact shifted domination |
| supplication_04/MaximalSeries_uncompiled.lean | Frontdoor.VariableTailEdge.variable_series_summable; supplication 01 | maximal digit summability |
| supplication_05/MaximalTail_uncompiled.lean | Frontdoor.VariableTailEdge.variableTail_bounds; supplication 01 | exact all-index shifted tail, constant 2 |
| main-endpoints/Endpoint_uncompiled.lean | supplications 03–05, transitively 01–02 | frozen three-field receiver inhabitant |

The original receiver and maximalDigitTerm remain definitionally unchanged.
The supplications operate on the parent variableTerm and variableTail rather
than importing the local receiver, so no reverse dependency or import cycle
is introduced. The existing recursive Lake glob registers these modules.
The public facade and compatibility import are unchanged. The global FDSP2
conditional theorem is intentionally left unchanged for independent AX work.
The original B-Tier.txt is retained as the historical derivation and index.

No new axiom, sorry, admitted research premise, parent FRONTDOOR source change,
global goal change, or provider pin adoption is intended. No Lean/Lake/kernel
execution, worker assignment, CI request, native result, certification,
database admission, or compiled-binary publication occurred in this batch.
Exact tactics, imports, casts, filter and power elaboration remain unverified.
