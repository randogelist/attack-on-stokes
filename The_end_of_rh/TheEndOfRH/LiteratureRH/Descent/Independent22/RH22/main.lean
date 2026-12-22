import TheEndOfRH.LiteratureRH.Descent.Independent22.RH22.Spine.Bridge

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH22
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Selected URH is the only theorem argument. -/
theorem main (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH22 selectedUniversal :=
  descend hu

#print axioms main
end TheEndOfRH.LiteratureRH.Descent.Independent22.RH22
