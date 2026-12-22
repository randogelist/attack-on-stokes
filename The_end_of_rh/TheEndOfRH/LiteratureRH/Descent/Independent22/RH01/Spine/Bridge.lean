import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.CX_RH01

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH01
open LanglandsAssembly TheEndOfRH.RHAxioms

theorem descend (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH01 :=
  URH_to_CX_RH01 (canonicalDirichletCover literalDirichletFamily selectedFamilies) hu

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH01
