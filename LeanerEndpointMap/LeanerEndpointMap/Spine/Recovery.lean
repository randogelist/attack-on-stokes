import LeanerEndpointMap.Spine.Audit
import OZDI_FIXED_PAIR_RECOVERY.main
import PreLean.Spine.Admission.PAHVRPNT
import OZDI_asym.FixedOrderZero

set_option autoImplicit false
set_option pp.fullNames true

-- N01 · For k ≥ 1 the derivative tails at 2k+1 and −2k generate the complete pair field and the reference field for every pair of cutoffs.
#check @OZDI.FixedPair.OZDI_FIXED_PAIR_RECOVERY
run_cmd LeanerEndpointMap.auditEndpoint "N01" ``OZDI.FixedPair.OZDI_FIXED_PAIR_RECOVERY

-- N02 · Arbitrary finite deletions of the derivative lists at 3 and −2 still allow recovery of every ζ(2j+1), j ≥ 1.
#check @OZDI.FixedPair.three_neg_two
run_cmd LeanerEndpointMap.auditEndpoint "N02" ``OZDI.FixedPair.three_neg_two

-- N03 · Any fixed finite subset of the reference field is recovered with a common finite derivative cutoff.
#check @OZDI.FixedPair.finite_block
run_cmd LeanerEndpointMap.auditEndpoint "N03" ``OZDI.FixedPair.finite_block

-- N04 · Finite-window recovery of the gradient and atomic transform with a uniform error estimate on each closed subdisk.
#check @Secondgen.Admission.exists_pTransform_finite_window
run_cmd LeanerEndpointMap.auditEndpoint "N04" ``Secondgen.Admission.exists_pTransform_finite_window

-- N05 · Numerical zetaJet independence over ℚ ↔ AHVRFiniteInequality.
#check @Secondgen.Admission.algebraicIndependent_iff_ahvr_finite_inequality
run_cmd LeanerEndpointMap.auditEndpoint "N05" ``Secondgen.Admission.algebraicIndependent_iff_ahvr_finite_inequality

-- N06 · Numerical zetaJet independence over ℚ ↔ log(ahvrScalarGrowth n)/n → 0.
#check @Secondgen.Admission.algebraicIndependent_iff_ahvr_scalar_log_rate
run_cmd LeanerEndpointMap.auditEndpoint "N06" ``Secondgen.Admission.algebraicIndependent_iff_ahvr_scalar_log_rate

-- N07 · At fixed r, order-zero independence over ℚ ↔ eventual dyadic separation for each nonzero rational polynomial.
#check @Secondgen.Admission.OZDI_FIXED_SHIFT_iff_dyadic
run_cmd LeanerEndpointMap.auditEndpoint "N07" ``Secondgen.Admission.OZDI_FIXED_SHIFT_iff_dyadic
