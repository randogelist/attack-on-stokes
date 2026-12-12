import ZETA7_GDMRH_CONDITIONAL.Spine.Arithmetic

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

end Zeta7GDMRH
