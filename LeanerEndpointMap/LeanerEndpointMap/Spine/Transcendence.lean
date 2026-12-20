import LeanerEndpointMap.Spine.Audit
import FDSP2_HYPERTRANSCENDENCE.main
import FDSN_ARITHMETICS.Spine.ArithmeticCriterion
import OZDI_asym.ZETA_FRONTIER.main

set_option autoImplicit false
set_option pp.fullNames true

-- T01 · The argument and all translated primitive Dirichlet L-derivatives are jointly algebraically independent over ℂ as right-half-plane germs.
#check @NumberTheory.FrontdoorSpecialisation2.Hyper.ordinary_with_argument
run_cmd LeanerEndpointMap.auditEndpoint "T01" ``NumberTheory.FrontdoorSpecialisation2.Hyper.ordinary_with_argument

-- T02 · Given a Twist, admissible code and b ≥ 2, all mixed jets are independent over the ordinary coefficient field.
#check @NumberTheory.FrontdoorSpecialisation2.Hyper.FDSP2_HYPERTRANSCENDENCE_TWIST
run_cmd LeanerEndpointMap.auditEndpoint "T02" ``NumberTheory.FrontdoorSpecialisation2.Hyper.FDSP2_HYPERTRANSCENDENCE_TWIST

-- T03 · For an admissible code at b ≥ 2, the untwisted family includes independent derivatives indexed by positive real dilations.
#check @NumberTheory.FrontdoorSpecialisation2.Hyper.FDSP2_CONTINUUM_DILATIONS
run_cmd LeanerEndpointMap.auditEndpoint "T03" ``NumberTheory.FrontdoorSpecialisation2.Hyper.FDSP2_CONTINUUM_DILATIONS

-- T04 · Linear independence of the prime rows over ℂ implies algebraic independence in the Dirichlet convolution algebra.
#check @NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics.FDSN_ARITHMETICS_PRIME_CRITERION
run_cmd LeanerEndpointMap.auditEndpoint "T04" ``NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics.FDSN_ARITHMETICS_PRIME_CRITERION

-- T05 · All ordinary derivatives of all nonnegative even zeta translates are jointly algebraically independent over ℂ(s) as right-half-plane germs.
#check @Secondgen.Admission.ZETA_FRONTIER
run_cmd LeanerEndpointMap.auditEndpoint "T05" ``Secondgen.Admission.ZETA_FRONTIER
