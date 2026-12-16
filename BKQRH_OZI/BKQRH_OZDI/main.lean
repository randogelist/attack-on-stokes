import BKQRH_OZDI.Spine.Reverse
import BKQRH_OZDI.Spine.RealAxis
namespace BKQRH_OZDI
open BKQ BKQ.RHRamanujan
def BKQRH_EXTENSION : Prop := CX_ARITHMETIC_TRANSPORT
theorem OZI_IFF_OZDI (hExt : BKQRH_EXTENSION) :
    AllOddIrrational ↔ OZDI.Statement :=
  ⟨hExt, fun h => reverse_of_real_axis h real_axis⟩
theorem equivalence (D : CanonicalBKQROddData)
    (hExt : BKQRH_EXTENSION) :
    CX_BKQRH ↔ RHZeta ∧ OZDI.Statement :=
  ⟨forward D hExt, reverse_of_readout D (OZI_IFF_OZDI hExt).mpr⟩
end BKQRH_OZDI
#print axioms BKQRH_OZDI.real_axis
#print axioms BKQRH_OZDI.OZI_IFF_OZDI
#print axioms BKQRH_OZDI.equivalence
