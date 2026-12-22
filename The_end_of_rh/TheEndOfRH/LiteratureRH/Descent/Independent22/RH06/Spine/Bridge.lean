import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH06
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH06. No other literature endpoint is a premise. -/
def Gap : Prop :=
  Nonempty selectedFamilies.finiteHecke.Object

theorem descend (hu : UNIVERSAL_RH selectedUniversal) (h : Gap) :
    CX_RH06 selectedFamilies.finiteHecke :=
  ⟨h, restrictRH (canonicalFiniteHeckeCover literalDirichletFamily selectedFamilies) hu⟩

theorem gap_iff (hu : UNIVERSAL_RH selectedUniversal) :
    Gap ↔ CX_RH06 selectedFamilies.finiteHecke :=
  ⟨descend hu, fun h => h.1⟩

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH06
