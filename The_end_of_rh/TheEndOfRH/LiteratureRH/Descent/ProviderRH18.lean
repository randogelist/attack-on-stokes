import TheEndOfRH.LiteratureRH.Descent.CanonicalProviders

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH18
open LanglandsAssembly

open CanonicalProviders

theorem provider (F : RHFamilyData) (C : ZeroCover F.hecke.marked (grandMarked F.grand))
    (L : F.hecke.Object) (z : ℂ) (hs : InCriticalStrip z) (hz : F.hecke.value L z = 0) :
    ZeroCover (grandMarked F.grand) (root F) ∧ Nonempty F.grand.Datum := by
  obtain ⟨M, _⟩ := C L z (show InCriticalStrip z ∧ F.hecke.value L z = 0 from ⟨hs, hz⟩)
  exact ⟨grand F, ⟨M⟩⟩

theorem descent (F : RHFamilyData) (C : ZeroCover F.hecke.marked (grandMarked F.grand))
    (L : F.hecke.Object) (z : ℂ) (hs : InCriticalStrip z) (hz : F.hecke.value L z = 0)
    (hu : UNIVERSAL_RH (root F)) : CX_RH18 F.grand := by
  obtain ⟨hc, hn⟩ := provider F C L z hs hz
  exact URH_to_CX_RH18 hc hn hu

#print axioms provider
#print axioms descent
end TheEndOfRH.LiteratureRH.Descent.ProviderRH18
