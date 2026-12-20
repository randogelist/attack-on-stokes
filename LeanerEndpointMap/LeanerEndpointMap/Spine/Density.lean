import LeanerEndpointMap.Spine.Audit
import OZDI_asym.DensityOne
import OZDI_asym.FixedOddSharp
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.main

set_option autoImplicit false
set_option pp.fullNames true

-- D01 · Subpower exceptions and density one for the bounded moving box of integer polynomial tests, with the specified margin.
#check @Secondgen.Admission.OZDI_Density_One_unconditional
run_cmd LeanerEndpointMap.auditEndpoint "D01" ``Secondgen.Admission.OZDI_Density_One_unconditional

-- D02 · Consecutive derivatives at 3. For n ≥ 20 the height n/2 − 1 works with the prescribed degree cap and margin. The supremum of slopes is 1/2.
#check @Secondgen.Admission.OZDI_FIXED_ODD_DERIVATIVE_DENSITY_SHARP
run_cmd LeanerEndpointMap.auditEndpoint "D02" ``Secondgen.Admission.OZDI_FIXED_ODD_DERIVATIVE_DENSITY_SHARP

-- D03 · A nonzero integer polynomial vanishing at h distinct centered sites ζ(2j+3)−1, j ≥ 1, has height > 2^(h²+4h−1).
#check @Secondgen.Admission.ODD_ZETA_HEIGHT_OBSTRUCTION
run_cmd LeanerEndpointMap.auditEndpoint "D03" ``Secondgen.Admission.ODD_ZETA_HEIGHT_OBSTRUCTION

-- D04 · Irrationality density one ↔ nonzero integer covers with o(N) missed rational sites and log height o(N²).
#check @Secondgen.Admission.ODD_ZETA_IRRATIONALITY_DENSITY_ONE_IFF_COVERS
run_cmd LeanerEndpointMap.auditEndpoint "D04" ``Secondgen.Admission.ODD_ZETA_IRRATIONALITY_DENSITY_ONE_IFF_COVERS

-- D05 · Conditional. PiOddIndependent → oddIrrCount N = N for every N. The upstream proof is outside this 4.33 import.
#check @Secondgen.Admission.ODD_ZETA_IRRATIONALITY_COUNT_of_hoffman
run_cmd LeanerEndpointMap.auditEndpoint "D05" ``Secondgen.Admission.ODD_ZETA_IRRATIONALITY_COUNT_of_hoffman
