import TheEndOfRH.LiteratureRH.Descent.Independent22.RH09.Spine.Bridge

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH09
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Conditional on this endpoint’s local input and selected URH. -/
theorem main (G : CompletedFamily) (hu : UNIVERSAL_RH selectedUniversal) (h : Gap G) :
    CX_RH09 G :=
  descend G hu h

#print axioms main
end TheEndOfRH.LiteratureRH.Descent.Independent22.RH09
