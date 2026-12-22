import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.CX_RH08

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH08
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH08. No other literature endpoint is a premise. -/
def Gap (A : ArtinHolomorphyData) : Prop :=
  Nonempty (ArtinRegularitySupply selectedUniversal A)

theorem descend (A : ArtinHolomorphyData) (hu : UNIVERSAL_RH selectedUniversal) (h : Gap A) :
    CX_RH08 A :=
  by
    obtain ⟨P⟩ := h
    exact URH_to_CX_RH08 P hu

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH08
