import BKQRH_OZDI.Spine.ArithmeticRH

noncomputable section
namespace OZI_RAMANUJAN_OZDI
open BKQ BKQ.RHRamanujan.Literature
open BKQRH_OZDI.FourierCertificate
abbrev CX_OZI : Prop := AllOddIrrational
abbrev Target : Prop := OZDI.Statement
def Relation (P : Probe) : Prop := P ≠ 0 ∧ value P = 0
def RelationFree : Prop := ∀ P : Probe, P ≠ 0 → value P ≠ 0
end OZI_RAMANUJAN_OZDI
