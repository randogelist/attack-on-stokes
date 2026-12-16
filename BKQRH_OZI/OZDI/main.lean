import OZDI.Spine.Receiver
namespace OZDI
open BKQ BKQ.RHRamanujan
theorem BKQRH_CX_TO_OZDI (D : CanonicalBKQROddData)
    (h : CX_BKQRH) (U : ZeroFamily) (hu : URH U)
    (hc : CX_ZERO_COVER U) : Statement :=
  receiver U hu hc ((BKQRH_IFF_RH_AND_ALL_ODD_IRRATIONAL D).mp h).2
end OZDI
#print axioms OZDI.residue_zero_iff
#print axioms OZDI.BKQRH_CX_TO_OZDI
