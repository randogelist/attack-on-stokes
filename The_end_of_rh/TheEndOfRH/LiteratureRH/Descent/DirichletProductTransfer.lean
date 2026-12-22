import TheEndOfRH.LiteratureRH.Descent.DirichletAllLevels
import TheEndOfRH.LiteratureRH.Descent.ArtinSignedProducts
import TheEndOfRH.LiteratureRH.Descent.DedekindSignedProducts

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DirichletProductTransfer
open LanglandsAssembly DirichletAllLevels ProviderRH08Dirichlet ArtinIntrinsic

theorem cover : StripCover literalDirichletFamily allLevels := by
  refine ⟨⟨(⟨1, inferInstance, 1⟩ : Label)⟩, ?_⟩
  intro D s h
  change InCriticalStrip s ∧ value D s = 0 at h
  exact ⟨prim D, h.1, (strip_iff D s h.1).mp h.2⟩

theorem primitive (h : CX_RH02) : UNIVERSAL_RH literalDirichletFamily := by
  intro D s hz
  change PrimitiveDirichletFactor at D
  letI := D.nonzero
  change InCriticalStrip s ∧ D.value s = 0 at hz
  exact @h D.modulus D.nonzero D.character D.primitive s hz.1.1 hz.1.2 hz.2

theorem levels_iff : CX_RH06 allLevels ↔ CX_RH02 := by
  constructor
  · intro h q inst χ _ s lo hi hz
    let D : Label := ⟨q, inst, χ⟩
    exact h.2 D s (show InCriticalStrip s ∧ value D s = 0 from ⟨⟨lo, hi⟩, hz⟩)
  · exact fun h => URH_to_CX_RH06 cover (primitive h)

theorem signed (h : CX_RH02) :
    NATIVE_ARTIN_RH (ArtinSignedProducts.products allLevels) ∧
    CX_RH07 (orders (ArtinSignedProducts.products allLevels)) :=
  ArtinSignedProducts.lift cover (primitive h)

theorem dedekind {K : Type} [Field K] [NumberField K]
    (P : DedekindSignedProducts.Factors K) (h : CX_RH02) : DedekindFieldRH K := by
  refine ⟨⟨DedekindSignedProducts.continuation P⟩, ?_⟩
  intro f s hs hz
  obtain ⟨j, _, hj⟩ := DedekindSignedProducts.support P f s hs hz
  exact (levels_iff.mpr h).2 (P.D j) s
    (show InCriticalStrip s ∧ value (P.D j) s = 0 from ⟨hs, hj⟩)

#print axioms levels_iff
#print axioms signed
#print axioms dedekind
end TheEndOfRH.LiteratureRH.Descent.DirichletProductTransfer
