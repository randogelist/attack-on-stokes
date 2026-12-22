import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.CX_RH14

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH14
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH14. No other literature endpoint is a premise. -/
def Gap (G : CompletedFamily) : Prop :=
  CompletedCover selectedUniversal G

theorem descend (G : CompletedFamily) (hu : UNIVERSAL_RH selectedUniversal) (h : Gap G) :
    CX_RH14 G :=
  URH_to_CX_RH14 (F := G) h hu

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH14
