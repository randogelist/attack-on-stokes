import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.CX_RH11

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH11
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH11. No other literature endpoint is a premise. -/
def Gap : Prop :=
  EllipticCover selectedUniversal

theorem descend (hu : UNIVERSAL_RH selectedUniversal) (h : Gap) :
    CX_RH11 :=
  URH_to_CX_RH11 h hu

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH11
