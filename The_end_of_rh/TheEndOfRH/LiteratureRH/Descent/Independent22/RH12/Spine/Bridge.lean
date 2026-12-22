import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.CX_RH12

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH12
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH12. No other literature endpoint is a premise. -/
def Gap (S : SymmetricPowerFamily) : Prop :=
  CompletedCover selectedUniversal S.completed

theorem descend (S : SymmetricPowerFamily) (hu : UNIVERSAL_RH selectedUniversal) (h : Gap S) :
    CX_RH12 S :=
  URH_to_CX_RH12 (F := S) h hu

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH12
