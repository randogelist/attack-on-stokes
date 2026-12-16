import CX_01_OZDI.Spine.S04_MomentRecovery
namespace CX01OZDI
-- WX: exact frozen CX_01 declaration not recovered.
-- Parameterized interface ONLY, not a new axiom or identification of CX_01.
def AdmissionBridge (CX : Prop) : Prop := CX → FunctionalRigidity
end CX01OZDI

namespace CX01OZDI
def BoundedAdmissionBridge (CX : Prop) : Prop := CX → BoundaryBounded

theorem bounded_admission_of_rigidity (CX : Prop) (h : AdmissionBridge CX) :
    BoundedAdmissionBridge CX := fun hc => bounded_of_rigidity (h hc)
end CX01OZDI
