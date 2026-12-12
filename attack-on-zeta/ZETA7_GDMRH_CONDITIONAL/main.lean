import ZETA7_GDMRH_CONDITIONAL.Spine.Arithmetic
import ZETA7_GDMRH_CONDITIONAL.Spine.ResidueCancellation
import ZETA7_GDMRH_CONDITIONAL.Spine.GaussDirection
import ZETA7_GDMRH_CONDITIONAL.Spine.CenteredComparison
import ZETA7_GDMRH_CONDITIONAL.Spine.ResolventRealReceiver

set_option autoImplicit false
noncomputable section

namespace Zeta7GDMRH

/-- Intermediate bridge endpoint, deliberately distinct from the pending
four-input ZETA7_GDMRH_CONDITIONAL_PUBLIC. -/
theorem ZETA7_CENTERED_DISK_BRIDGE_PUBLIC
    (h : CenteredPrimeDiskCofinalSeven) :
    Irrational (AttackOnZetaSeriousCandidateKGRH.oddZeta 3) :=
  zeta7_irrational_of_centeredDiskCofinal h

#check ZETA7_CENTERED_DISK_BRIDGE_PUBLIC
#print axioms ZETA7_CENTERED_DISK_BRIDGE_PUBLIC

#check kingsPrincipalResidueSequence_tendsto_zero
#print axioms kingsPrincipalResidueSequence_tendsto_zero

/-- Partial GDMRH receiver: the exact analytic comparison is an
explicit outstanding proof obligation. This is NOT the final four-input
ZETA7_GDMRH_CONDITIONAL_PUBLIC. -/
theorem ZETA7_GDMRH_COMPARISON_RECEIVER_PUBLIC
    (hG : GDMRHCofinalSeven) (hP : GDMRHComparisonProviderSeven) :
    Irrational (AttackOnZetaSeriousCandidateKGRH.oddZeta 3) :=
  ZETA7_CENTERED_DISK_BRIDGE_PUBLIC
    (centeredPrimeDiskCofinalSeven_of_gdmrhComparison hG hP)

#check kingsGauss_inversion
#print axioms kingsGauss_inversion
#check KINGSApproximantsSeven.phase_tendsto
#print axioms KINGSApproximantsSeven.phase_tendsto
#check ZETA7_GDMRH_COMPARISON_RECEIVER_PUBLIC
#print axioms ZETA7_GDMRH_COMPARISON_RECEIVER_PUBLIC

#check realPrime_mixed_difference_bound
#print axioms realPrime_mixed_difference_bound
#check GDMRHSliceSeven.R_differentiableOn
#print axioms GDMRHSliceSeven.R_differentiableOn
#check ZETA7_GDMRH_MIXED_REAL_RECEIVER_PUBLIC
#print axioms ZETA7_GDMRH_MIXED_REAL_RECEIVER_PUBLIC

end Zeta7GDMRH
