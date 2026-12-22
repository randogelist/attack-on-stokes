import TheEndOfRH.LiteratureRH.Descent.Independent22.RH12.Spine.Bridge

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH12
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Conditional on this endpoint’s local input and selected URH. -/
theorem main (S : SymmetricPowerFamily) (hu : UNIVERSAL_RH selectedUniversal) (h : Gap S) :
    CX_RH12 S :=
  descend S hu h

#print axioms main
end TheEndOfRH.LiteratureRH.Descent.Independent22.RH12
