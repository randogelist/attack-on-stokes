import OZDI.main
namespace BKQRH_OZDI
open BKQ BKQ.RHRamanujan
def CX_ARITHMETIC_TRANSPORT : Prop :=
  AllOddIrrational → OZDI.Statement
theorem forward (D : CanonicalBKQROddData)
    (cx : CX_ARITHMETIC_TRANSPORT) (h : CX_BKQRH) :
    RHZeta ∧ OZDI.Statement := by
  have hb := (BKQRH_IFF_RH_AND_ALL_ODD_IRRATIONAL D).mp h
  exact ⟨hb.1, cx hb.2⟩
theorem reverse_of_readout (D : CanonicalBKQROddData)
    (readout : OZDI.Statement → AllOddIrrational)
    (h : RHZeta ∧ OZDI.Statement) : CX_BKQRH :=
  (BKQRH_IFF_RH_AND_ALL_ODD_IRRATIONAL D).mpr ⟨h.1, readout h.2⟩
end BKQRH_OZDI
