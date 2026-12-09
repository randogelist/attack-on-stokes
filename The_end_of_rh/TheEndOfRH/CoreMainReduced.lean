import TheEndOfRH.CoreMain
import TheEndOfRH.Endpoints.DedekindRH.LiteralCoverage
import TheEndOfRH.Endpoints.FiniteHeckeGRH.FromDedekind
import TheEndOfRH.Endpoints.ArtinRH.NativeMeromorphicDescent
import TheEndOfRH.Endpoints.CategoricalEndpoint.Transport

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Preserve the existing represented families but use the canonical literal
Dedekind family. This does not change the fixed Universal family U. -/
def RHFamilyData.withLiteralDedekind (F : RHFamilyData) : RHFamilyData :=
  { F with dedekind := literalDedekindFamily }

/-- Alternative, narrower proof interfaces. The class-field Euler
factorization and Brauer germ factorization remain actual arithmetic inputs.
No RH assertion is supplied as a field. -/
structure ReducedDownwardCoverage (U : UniversalCompletedLFamily)
    (F : RHFamilyData) where
  grand : GrandSubfamilyEmbedding F.grand U
  hecke : ZeroCover F.hecke.marked (grandMarked F.grand)
  dedekind : ZeroCover (dedekindMarked literalDedekindFamily) F.hecke.marked
  continuation : AllDedekindContinuationsExist
  heckeHol : HeckePuncturedHolomorphy F.finiteHecke
  heckeEuler : HeckeEulerFactorizationSupply F.finiteHecke
  nativeArtin : NativeArtinMeromorphicFamily
  brauer : BrauerGermFactorization F.finiteHecke nativeArtin
  artinReadout : NativeArtinOrderReadout F.artin nativeArtin
  dirichlet : ZeroCover literalDirichletFamily U
  motivic : ZeroCover F.motivic.marked U

/-- The arithmetic branch is now literal Dedekind -> finite Hecke ->
native meromorphic Artin -> signed Artin. The independent literal
Dirichlet branch bypasses cyclotomic factorization for the same U. -/
theorem assembleDownwardsReduced (U : UniversalCompletedLFamily)
    (F : RHFamilyData) (C : ReducedDownwardCoverage U F)
    (hu : UNIVERSAL_RH U) (hs : SHARP_AHVRPNT) :
    RHFamilyTreeResults U F.withLiteralDedekind ∧ NATIVE_ARTIN_RH C.nativeArtin := by
  have hg := UNIVERSAL_TO_GRAND U F.grand C.grand hu
  have hh := GRAND_TO_GENERAL_HECKE F.grand F.hecke C.hecke hg
  have hd := GENERAL_HECKE_TO_REPRESENTED_DEDEKIND
    F.hecke literalDedekindFamily C.dedekind hh
  have ha := ALL_FIELD_DEDEKIND_OF_LITERAL C.continuation hd
  have hgal := ALL_FIELD_TO_GALOIS ha
  have hab := GALOIS_TO_ABELIAN hgal
  have hf := ALL_FIELD_DEDEKIND_TO_FINITE_HECKE
    F.finiteHecke C.heckeHol C.heckeEuler ha
  have hn := FINITE_HECKE_TO_NATIVE_ARTIN F.finiteHecke C.nativeArtin C.brauer hf
  have hart := NATIVE_ARTIN_TO_SIGNED_ARTIN F.artin C.nativeArtin C.artinReadout hn
  have hdir := DIRICHLET_GRH_OF_UNIVERSAL_COVER U C.dirichlet hu
  refine ⟨?_, hn⟩
  exact {
    universal := hu
    categorical := UNIVERSAL_TO_CATEGORICAL U hu
    grand := hg
    generalHecke := hh
    representedDedekind := hd
    allFieldDedekind := ha
    galoisDedekind := hgal
    abelianDedekind := hab
    finiteHecke := hf
    artin := hart
    dirichlet := hdir
    character := fun _ _ χ hp => DIRICHLET_TO_CHARACTER hdir χ hp
    riemann := DIRICHLET_TO_RIEMANN hdir
    motivic := UNIVERSAL_TO_MOTIVIC U F.motivic C.motivic hu
    sharp := hs }

/-- New semantic entry, pending native work check. -/
theorem THE_END_OF_RH_REDUCED_SEMANTIC (U : UniversalCompletedLFamily)
    (F : RHFamilyData) (C : ReducedDownwardCoverage U F)
    (h : MASTER_CONJECTURE_SEMANTIC U) :
    RHFamilyTreeResults U F.withLiteralDedekind ∧ NATIVE_ARTIN_RH C.nativeArtin :=
  assembleDownwardsReduced U F C
    (MASTER_SEMANTIC_TO_UNIVERSAL_RH U h)
    (MASTER_SEMANTIC_TO_SHARP_AHVRPNT U h)

end TheEndOfRH
