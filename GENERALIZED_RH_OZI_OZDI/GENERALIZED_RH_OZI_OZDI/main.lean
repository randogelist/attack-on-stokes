import GENERALIZED_RH_OZI_OZDI.Spine.Nodes
namespace GeneralizedRHOdd
structure ResearchFoundation where
  GR : Prop
  URH : Prop
  A32 : Prop
  A33 : Prop
  A48 : Prop
  A11 : Prop
def ResearchFoundation.Holds (F : ResearchFoundation) : Prop := F.GR ∧ F.URH ∧ F.A32 ∧ F.A33 ∧ F.A48 ∧ F.A11
def WX01 (F : ResearchFoundation) : Prop := F.Holds → OZI
def WX02 (F : ResearchFoundation) : Prop := F.Holds → OZI → OZDI
theorem admittedSpine (F : ResearchFoundation) (h : F.Holds) (b1 : WX01 F) (b2 : WX02 F) : OZI ∧ OZDI := ⟨b1 h, b2 h (b1 h)⟩
end GeneralizedRHOdd
