import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.CX_RH21

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH21
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH21. No other literature endpoint is a premise. -/
def Gap (G : WeilFamily) : Prop :=
  WeilSpectralCover selectedUniversal G

theorem descend (G : WeilFamily) (hu : UNIVERSAL_RH selectedUniversal) (h : Gap G) :
    CX_RH21 G :=
  URH_to_CX_RH21 (F := G) h hu

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH21
