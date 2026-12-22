import TheEndOfRH.LiteratureRH.Descent.Independent22.RH08.Spine.Bridge

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH08
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Conditional on this endpoint’s local input and selected URH. -/
theorem main (A : ArtinHolomorphyData) (hu : UNIVERSAL_RH selectedUniversal) (h : Gap A) :
    CX_RH08 A :=
  descend A hu h

#print axioms main
end TheEndOfRH.LiteratureRH.Descent.Independent22.RH08
