import CanonicalURH.Spine.Public
import RiemannHypothesis.FromDirichlet

/-! All transfers keep the same source registry. Coverage is a statement
about the marks and is independent of the line hypothesis. -/
set_option autoImplicit false
namespace URH
open TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly

variable {D : Type*} (R : Registry D)

theorem to_GRH
    (cover : URH.ZeroCover literalDirichletFamily (CanonicalURH.imageFamily (Mark R)))
    (h : Canonical R) : DIRICHLET_GRH :=
  DIRICHLET_GRH_OF_UNIVERSAL_COVER _ cover
    ((CanonicalURH.full_image R.marks).mp h.2)

theorem to_RH
    (cover : URH.ZeroCover literalDirichletFamily (CanonicalURH.imageFamily (Mark R)))
    (h : Canonical R) : CLASSICAL_RH :=
  DIRICHLET_TO_RIEMANN (to_GRH R cover h)

theorem to_DedekindGRH (existence : AllDedekindContinuationsExist)
    (cover : URH.ZeroCover (dedekindMarked literalDedekindFamily)
      (CanonicalURH.imageFamily (Mark R)))
    (h : Canonical R) : ALL_FIELD_DEDEKIND_RH :=
  ALL_FIELD_DEDEKIND_OF_LITERAL existence
    (restrictRH cover ((CanonicalURH.full_image R.marks).mp h.2))

/-- The project Artin conclusion controls both signs. A signed Brauer
product and regular finite Hecke rows handle poles as well as zeros. -/
theorem to_ArtinRH (A : ArtinOrderFamily)
    (realize : ∀ L : A.Object, ∃ f ∈ R.rows .artin,
      ∀ z, InCriticalStrip z → A.signedOrder L z = f z)
    (regular : CanonicalURH.regularRows (R.rows .finiteHecke))
    (brauer : R.ProductPresentation .artin .finiteHecke)
    (h : Canonical R) : FINITE_IMAGE_ARTIN_RH A := by
  intro L z hs hn
  obtain ⟨f,hf,eq⟩ := realize L
  rw [eq z hs] at hn
  have covers := CanonicalURH.signed_support regular (R.product_signed brauer)
  have hz : z ∈ R.zeros .finiteHecke := by
    rcases lt_or_gt_of_ne hn with neg | pos
    · exact covers.2 ⟨f,hf,neg⟩
    · exact covers.1 ⟨f,hf,pos⟩
  obtain ⟨j,_,hj⟩ := (R.zero_iff .finiteHecke z).mp hz
  exact (admission_iff R).mp h.2 j z hj

theorem to_GrandRH (F : LanglandsFamily)
    (cover : URH.ZeroCover (grandMarked F) (CanonicalURH.imageFamily (Mark R)))
    (h : Canonical R) : GRAND_RH F :=
  restrictRH cover ((CanonicalURH.full_image R.marks).mp h.2)

theorem to_MotivicRH (M : StripLFamily)
    (cover : URH.ZeroCover M.marked (CanonicalURH.imageFamily (Mark R)))
    (h : Canonical R) : MOTIVIC_RH M :=
  restrictRH cover ((CanonicalURH.full_image R.marks).mp h.2)

theorem to_Selected
    (cover : URH.ZeroCover selectedUniversal (CanonicalURH.imageFamily (Mark R)))
    (h : Canonical R) : Selected :=
  restrictRH cover ((CanonicalURH.full_image R.marks).mp h.2)

end URH
