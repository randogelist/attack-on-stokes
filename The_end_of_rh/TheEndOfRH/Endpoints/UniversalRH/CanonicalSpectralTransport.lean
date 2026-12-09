import TheEndOfRH.Endpoints.UniversalRH.CanonicalFamily
import TheEndOfRH.Endpoints.CategoricalEndpoint.Transport

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- The tagged family inclusions give actual spectral morphisms,
without choosing a target witness from an existential ZeroCover. -/
def canonicalBranchSpectralHom (U : UniversalCompletedLFamily)
    (F : RHFamilyData) (i : DownwardFamilyTag) :
    SpectralHom (downwardTagFamily U F i) (canonicalDownwardFamily U F) where
  toFun := fun p =>
    ⟨(taggedFamilyInclusion (downwardTagFamily U F) i p.val.1, p.val.2),
      taggedFamilyInclusion_zero (downwardTagFamily U F) i
        p.val.1 p.val.2 p.property⟩
  preserves_zero := fun _ => rfl

/-- The counit square for each branch of the chosen universal family. -/
theorem CANONICAL_BRANCH_COUNIT_NATURAL
    (U : UniversalCompletedLFamily) (F : RHFamilyData)
    (i : DownwardFamilyTag) :
    realLocusCounit (canonicalDownwardFamily U F) ∘
        (canonicalBranchSpectralHom U F i).realMap =
      (canonicalBranchSpectralHom U F i).toFun ∘
        realLocusCounit (downwardTagFamily U F i) :=
  SpectralHom.realLocus_natural (canonicalBranchSpectralHom U F i)

/-- Once the covered universal family is known to satisfy RH, each branch
has its own real-locus isomorphism by downward transport. -/
def canonicalBranchRealLocusEquiv
    (U : UniversalCompletedLFamily) (F : RHFamilyData)
    (i : DownwardFamilyTag)
    (h : UNIVERSAL_RH (canonicalDownwardFamily U F)) :
    RealLocus (downwardTagFamily U F i) ≃
      SpectralObject (downwardTagFamily U F i) :=
  realLocusEquivOfUniversal (downwardTagFamily U F i)
    (SPECTRAL_HOM_DOWNWARD_RH (canonicalBranchSpectralHom U F i) h)

end TheEndOfRH
