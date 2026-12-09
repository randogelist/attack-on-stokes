import TheEndOfRH.Providers.Coverage

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

theorem GENERAL_HECKE_TO_REPRESENTED_DEDEKIND
    (H : StripLFamily) (D : DedekindFamily)
    (C : ZeroCover (dedekindMarked D) H.marked)
    (h : GENERAL_HECKE_GRH H) : REPRESENTED_DEDEKIND_RH D :=
  restrictRH C h

/-- AX08: shorter existing Grand -> represented Dedekind route. -/
theorem GRAND_TO_REPRESENTED_DEDEKIND
    (F : LanglandsFamily) (D : DedekindFamily)
    (C : DedekindSubfamilyEmbedding D F)
    (h : GRAND_RH F) : REPRESENTED_DEDEKIND_RH D :=
  GRAND_RH_PLUS_TO_DEDEKIND_RH C h

/-- Exact nonvacuous all-field identification. -/
theorem REPRESENTED_TO_ALL_FIELD_DEDEKIND (D : DedekindFamily)
    (C : DedekindAllFieldCoverage D)
    (h : REPRESENTED_DEDEKIND_RH D) : ALL_FIELD_DEDEKIND_RH := by
  intro K _ _
  refine ⟨C.continuation K, ?_⟩
  intro f ρ hs hz
  obtain ⟨L, hL⟩ := C.zero_cover K f ρ hs hz
  exact h L ρ hL

end TheEndOfRH
