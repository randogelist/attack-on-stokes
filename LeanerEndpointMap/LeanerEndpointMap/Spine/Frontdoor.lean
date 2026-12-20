import LeanerEndpointMap.Spine.Audit
import Frontdoor.ProjectAssembly

set_option autoImplicit false
set_option pp.fullNames true

-- F01 · For each base b ≥ 2, the nested compact perfect irrational sets realize every dimension in [0,1].
#check @NumberTheory.Frontdoor.frontdoor_native
run_cmd LeanerEndpointMap.auditEndpoint "F01" ``NumberTheory.Frontdoor.frontdoor_native

-- F02 · For 0 < s < 1 and b ≥ 2 the constructed set has positive finite s-dimensional Hausdorff measure.
#check @NumberTheory.Frontdoor.native_hausdorffMeasure_critical
run_cmd LeanerEndpointMap.auditEndpoint "F02" ``NumberTheory.Frontdoor.native_hausdorffMeasure_critical
