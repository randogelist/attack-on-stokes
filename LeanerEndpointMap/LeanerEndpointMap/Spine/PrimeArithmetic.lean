import LeanerEndpointMap.Spine.Audit
import RHRedPrimeRoot.Spine.Window
import FRONTIER_PRIME.ExpandedArithmeticChecks
import FRONTIER_PRIME.ExpandedAnalysis

set_option autoImplicit false
set_option pp.fullNames true

-- P06 · For M > 0 divisible by 4, a width H depending only on M works eventually for every fixed A and all k ≥ 2 with M^k ≤ U^A. The root is 1 mod M^k and U < log p ≤ U+H.
#check @RHRedPrimeRoot.fixed_log_root_window
run_cmd LeanerEndpointMap.auditEndpoint "P06" ``RHRedPrimeRoot.fixed_log_root_window

-- P07 · Joint sieve, summability, splitting, degree, discriminant and Euler-product results. No GRH premise in this conjunction.
#check @FrontierPrime.Expanded.E01_through_E08
run_cmd LeanerEndpointMap.auditEndpoint "P07" ``FrontierPrime.Expanded.E01_through_E08

-- P08 · Conditional. E09_Family supplies E02 and E03 and the implication CX_DedekindGRH → E15_RealTailStatement.
#check @FrontierPrime.Expanded.FRONTIER_PRIME_FINAL_OF_E09
run_cmd LeanerEndpointMap.auditEndpoint "P08" ``FrontierPrime.Expanded.FRONTIER_PRIME_FINAL_OF_E09
