import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.CX_RH02

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH02
open LanglandsAssembly TheEndOfRH.RHAxioms

theorem descend (hu : UNIVERSAL_RH selectedUniversal) :
    CX_RH02 :=
  URH_to_CX_RH02 (canonicalDirichletCover literalDirichletFamily selectedFamilies) hu

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH02
