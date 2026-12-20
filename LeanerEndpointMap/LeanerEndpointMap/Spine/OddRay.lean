import LeanerEndpointMap.Spine.Audit
import OZDI_asym.ZETA_FRONTIER_ODD_SPECIALISATION.main
import OZDI_asym.RationalShift.main
import OZDI_asym.main
import OZDI_asym.FixedOrderZero

set_option autoImplicit false
set_option pp.fullNames true

-- Z01 · On every infinite A ⊆ ℕ all derivative and shift sequences are algebraically independent over ℂ(r) modulo finitely many indices.
#check @Secondgen.Admission.OZDIAsym.OddSpecialisation.jets_independent
run_cmd LeanerEndpointMap.auditEndpoint "Z01" ``Secondgen.Admission.OZDIAsym.OddSpecialisation.jets_independent

-- Z02 · Order-zero odd translates over ℂ(r) on every infinite set generate a domain whose fraction field has transcendence degree ℵ₀.
#check @Secondgen.Admission.ZETA_FRONTIER_ODD_SPECIALISATION
run_cmd LeanerEndpointMap.auditEndpoint "Z02" ``Secondgen.Admission.ZETA_FRONTIER_ODD_SPECIALISATION

-- Z03 · A fixed R ∈ ℂ(r) agrees with ζ(2r+3) only finitely often off the poles of R.
#check @Secondgen.Admission.ZETA_FRONTIER_ODD_FINITE_COINCIDENCES
run_cmd LeanerEndpointMap.auditEndpoint "Z03" ``Secondgen.Admission.ZETA_FRONTIER_ODD_FINITE_COINCIDENCES

-- Z04 · All derivative sequences on any infinite index set over ℚ(r), with a domain and transcendence degree ℵ₀.
#check @Secondgen.Admission.OZDI_RATIONAL_SHIFT_ON_INFINITE
run_cmd LeanerEndpointMap.auditEndpoint "Z04" ``Secondgen.Admission.OZDI_RATIONAL_SHIFT_ON_INFINITE

-- Z05 · Every fixed finite family of nonzero complex polynomial tests eventually clears (r+1)^(−2r) with a common tail.
#check @Secondgen.Admission.OZDI_asym
run_cmd LeanerEndpointMap.auditEndpoint "Z05" ``Secondgen.Admission.OZDI_asym

-- Z06 · Each nonzero polynomial in r with jet-test coefficients has a nonzero leading limit after exponential and power normalization.
#check @Secondgen.Admission.OZDIAsym.FixedOrderZero.polynomial_leading
run_cmd LeanerEndpointMap.auditEndpoint "Z06" ``Secondgen.Admission.OZDIAsym.FixedOrderZero.polynomial_leading

-- Z07 · Every fixed nonzero polynomial over ℂ[r] in a finite odd-zeta window vanishes only finitely often.
#check @Secondgen.Admission.OZDI_FIXED_ORDER_ZERO_finite
run_cmd LeanerEndpointMap.auditEndpoint "Z07" ``Secondgen.Admission.OZDI_FIXED_ORDER_ZERO_finite
