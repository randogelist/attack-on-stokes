import BKQRH_OZDI.Spine.Transport
namespace BKQRH_OZDI
open BKQ BKQ.RHRamanujan

-- Native zero-family RH formulation; distinct from the quadratic receiver.
def OZDIRH (U : OZDI.ZeroFamily) : Prop := OZDI.URH U

theorem BKQRH_OZDIRH_conditional
    (D : CanonicalBKQROddData) (U : OZDI.ZeroFamily)
    (hBK : CX_BKQRH) (hRH : OZDIRH U)
    (hCover : OZDI.CX_ZERO_COVER U) : OZDI.Statement := by
  have h := (BKQRH_IFF_RH_AND_ALL_ODD_IRRATIONAL D).mp hBK
  exact OZDI.receiver U hRH hCover h.2

theorem BKQRH_OZDI_native_transport
    (D : CanonicalBKQROddData)
    (hBK : CX_BKQRH) (hCX : CX_ARITHMETIC_TRANSPORT) :
    OZDI.Statement :=
  (forward D hCX hBK).2

end BKQRH_OZDI
#print axioms BKQRH_OZDI.BKQRH_OZDIRH_conditional
#print axioms BKQRH_OZDI.BKQRH_OZDI_native_transport
