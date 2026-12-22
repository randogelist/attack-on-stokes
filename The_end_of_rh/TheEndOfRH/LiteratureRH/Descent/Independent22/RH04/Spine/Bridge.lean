import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH04
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH04. No other literature endpoint is a premise. -/
def Gap : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], NumberField.IsCMField K →
    Nonempty (DedekindContinuation K)

theorem descend (hu : UNIVERSAL_RH selectedUniversal) (h : Gap) :
    CX_RH04 :=
  by
    intro K fld nf hK
    refine ⟨h K hK, ?_⟩
    intro f s hs hz
    obtain ⟨M,hM⟩ := canonicalLiteralDedekindCover literalDirichletFamily selectedFamilies
      f.toLiteralValue s (show InCriticalStrip s ∧ f.value s = 0 from ⟨hs,hz⟩)
    exact hu M s hM

theorem gap_iff (hu : UNIVERSAL_RH selectedUniversal) : Gap ↔ CX_RH04 :=
  ⟨descend hu, fun h K _ _ hK => (h K hK).1⟩

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH04
