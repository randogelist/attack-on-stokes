import UniversalRH.AxiomaticContext
import TheEndOfRH.LiteratureRH.Descent.Spine.Covers

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RH05
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- Local input for RH05. No other literature endpoint is a premise. -/
def Gap : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K)

theorem descend (hu : UNIVERSAL_RH selectedUniversal) (h : Gap) :
    CX_RH05 :=
  by
    intro K fld nf
    refine ⟨h K, ?_⟩
    intro f s hs hz
    obtain ⟨M,hM⟩ := canonicalLiteralDedekindCover literalDirichletFamily selectedFamilies
      f.toLiteralValue s (show InCriticalStrip s ∧ f.value s = 0 from ⟨hs,hz⟩)
    exact hu M s hM

theorem gap_iff (hu : UNIVERSAL_RH selectedUniversal) : Gap ↔ CX_RH05 :=
  ⟨descend hu, fun h K _ _ => (h K).1⟩

end TheEndOfRH.LiteratureRH.Descent.Independent22.RH05
