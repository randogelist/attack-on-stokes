import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.CX_RH16

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH16
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH16. No other literature endpoint is a premise. -/
def Gap (G : CompletedFamily) : Prop :=
  UnitaryCover selectedUniversal G

theorem descend (G : CompletedFamily) (hu : UNIVERSAL_RH selectedUniversal) (h : Gap G) :
    CX_RH16 G :=
  URH_to_CX_RH16 (F := G) h hu

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH16
