import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.CX_RH13

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH13
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH13. No other literature endpoint is a premise. -/
def Gap (G : CompletedFamily) : Prop :=
  CompletedCover selectedUniversal G ∧ (∀ L, G.weight L = 1)

theorem descend (G : CompletedFamily) (hu : UNIVERSAL_RH selectedUniversal) (h : Gap G) :
    CX_RH13 G :=
  URH_to_CX_RH13 (F := G) h.1 h.2 hu

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH13
