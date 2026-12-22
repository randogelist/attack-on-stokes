import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.CX_RH15

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH15
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH15. No other literature endpoint is a premise. -/
def Gap (G : CompletedFamily) : Prop :=
  UnitaryCover selectedUniversal G

theorem descend (G : CompletedFamily) (hu : UNIVERSAL_RH selectedUniversal) (h : Gap G) :
    CX_RH15 G :=
  URH_to_CX_RH15 (F := G) h hu

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH15
