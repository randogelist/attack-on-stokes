import BKQRH_OZDI.Spine.Transport
namespace BKQRH_OZDI
open BKQ BKQ.RHRamanujan
theorem equivalence (D : CanonicalBKQROddData)
    (cx : CX_ARITHMETIC_TRANSPORT)
    (readout : OZDI.Statement → AllOddIrrational) :
    CX_BKQRH ↔ RHZeta ∧ OZDI.Statement :=
  ⟨forward D cx, reverse_of_readout D readout⟩
end BKQRH_OZDI
#print axioms BKQRH_OZDI.forward
#print axioms BKQRH_OZDI.equivalence
