import TheEndOfRH.Providers.Coverage

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- AX05: the real-locus counit is an isomorphism on underlying sets. -/
theorem UNIVERSAL_TO_CATEGORICAL (U : UniversalCompletedLFamily)
    (h : UNIVERSAL_RH U) : UNIVERSAL_CATEGORICAL_ENDPOINT U := by
  constructor
  · intro a b hab
    exact Subtype.ext hab
  · intro p
    exact ⟨⟨p, h p.val.1 p.val.2 p.property⟩, rfl⟩

/-- AX07: exact existing Grand receiver. -/
theorem UNIVERSAL_TO_GRAND (U : UniversalCompletedLFamily)
    (F : LanglandsFamily) (C : GrandSubfamilyEmbedding F U)
    (h : UNIVERSAL_RH U) : GRAND_RH F :=
  UNIVERSAL_RH_PLUS_TO_GRAND_RH_PLUS C h

theorem GRAND_TO_GENERAL_HECKE (F : LanglandsFamily) (H : StripLFamily)
    (C : ZeroCover H.marked (grandMarked F))
    (h : GRAND_RH F) : GENERAL_HECKE_GRH H :=
  restrictRH C h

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

theorem ALL_FIELD_TO_GALOIS (h : ALL_FIELD_DEDEKIND_RH) :
    GALOIS_DEDEKIND_RH := by
  intro K _ _ _
  exact h K

theorem GALOIS_TO_ABELIAN (h : GALOIS_DEDEKIND_RH) :
    ABELIAN_DEDEKIND_RH := by
  intro K _ _ hK
  exact h K hK.1

theorem UNIVERSAL_TO_MOTIVIC (U : UniversalCompletedLFamily)
    (M : StripLFamily) (C : ZeroCover M.marked U)
    (h : UNIVERSAL_RH U) : MOTIVIC_RH M :=
  restrictRH C h

end TheEndOfRH
