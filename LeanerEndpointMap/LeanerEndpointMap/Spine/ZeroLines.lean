import LeanerEndpointMap.Spine.Audit
import Main
import RHRed.RadialOrbitDirect
import SemiNativeGRH

set_option autoImplicit false
set_option pp.fullNames true

-- R01 · Compact dependency. The zeta zero-line statement with trivial zeros and s = 1 excluded.
#check @riemannHypothesis
run_cmd LeanerEndpointMap.auditEndpoint "R01" ``riemannHypothesis

-- R02 · Every character of positive modulus. Re s > 1/2, excluding the principal pole.
#check @LFunction_ne_zero_of_half_lt_re
run_cmd LeanerEndpointMap.auditEndpoint "R02" ``LFunction_ne_zero_of_half_lt_re

-- R03 · Every Dirichlet character at positive modulus. Every zero in the open critical strip has real part 1/2.
#check @LFunction_eq_zero_re
run_cmd LeanerEndpointMap.auditEndpoint "R03" ``LFunction_eq_zero_re

-- R04 · One-sided eventual primeError bound for d prime in class 9239 mod 18480, with 0 < ε/6 and ε < 1/100.
#check @RHRed.RadialOrbit.fixedBound
run_cmd LeanerEndpointMap.auditEndpoint "R04" ``RHRed.RadialOrbit.fixedBound

-- R05 · Project application of the fixed bound to the root RiemannHypothesis proposition. Uses compact arithmetic.
#check @RHRed.RadialOrbit.closedRH
run_cmd LeanerEndpointMap.auditEndpoint "R05" ``RHRed.RadialOrbit.closedRH

-- R06 · Cyclotomic log-product lower bound at j! for j ≥ 3 with β = 1/2 + 1/(2j).
#check @SemiNativeGRH.factorialProductLower
run_cmd LeanerEndpointMap.auditEndpoint "R06" ``SemiNativeGRH.factorialProductLower

-- R07 · All-character Dirichlet zero-line result via the factorial product. Shares compact inputs with the other routes.
#check @SemiNativeGRH.zeros_on_line
run_cmd LeanerEndpointMap.auditEndpoint "R07" ``SemiNativeGRH.zeros_on_line
