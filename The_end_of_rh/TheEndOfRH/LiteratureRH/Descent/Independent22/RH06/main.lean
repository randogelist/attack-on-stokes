import TheEndOfRH.LiteratureRH.Descent.Independent22.RH06.Spine.Bridge

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH06
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Conditional on this endpoint’s local input and selected URH. -/
theorem main (hu : UNIVERSAL_RH selectedUniversal) (h : Gap) :
    CX_RH06 selectedFamilies.finiteHecke :=
  descend hu h

#print axioms main
end TheEndOfRH.LiteratureRH.Descent.Independent22.RH06
