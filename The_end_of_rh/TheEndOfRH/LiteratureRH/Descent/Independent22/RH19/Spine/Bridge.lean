import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.CX_RH19

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH19
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH19. No other literature endpoint is a premise. -/
def Gap (G : CompletedFamily) : Prop :=
  CompletedCover selectedUniversal G

theorem descend (G : CompletedFamily) (hu : UNIVERSAL_RH selectedUniversal) (h : Gap G) :
    CX_RH19 G :=
  URH_to_CX_RH19 (F := G) h hu

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH19
