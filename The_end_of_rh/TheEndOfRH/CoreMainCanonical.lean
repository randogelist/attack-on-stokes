import TheEndOfRH.CoreMain
import TheEndOfRH.Endpoints.UniversalRH.CanonicalFamily
import TheEndOfRH.Endpoints.ArtinRH.NativeMeromorphicDescent

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Remaining genuine analytic and arithmetic input for the direct
covered-family route. In contrast to ExactFamilyCoverage and
ReducedDownwardCoverage, no inter-family zero cover is an input.
The Hecke family is included directly rather than reached via the
class-field product. The signed Artin endpoint is still read from
actual meromorphic orders, never marked as a zero-only family. -/
structure CanonicalDownwardProviders (F : RHFamilyData) where
  continuation : AllDedekindContinuationsExist
  nativeArtin : NativeArtinMeromorphicFamily
  brauer : BrauerGermFactorization F.finiteHecke nativeArtin
  artinReadout : NativeArtinOrderReadout F.artin nativeArtin

/-- Full output record with the original represented Dedekind endpoint
retained. All named covers are constructed. The literal all-field
Dedekind endpoint still needs analytic continuation existence. -/
theorem assembleDownwardsCanonical (U : UniversalCompletedLFamily)
    (F : RHFamilyData) (P : CanonicalDownwardProviders F)
    (hu : UNIVERSAL_RH (canonicalDownwardFamily U F))
    (hs : SHARP_AHVRPNT) :
    RHFamilyTreeResults (canonicalDownwardFamily U F) F ∧
      NATIVE_ARTIN_RH P.nativeArtin ∧ UNIVERSAL_RH U := by
  let V := canonicalDownwardFamily U F
  have hg : GRAND_RH F.grand :=
    restrictRH (canonicalGrandCover U F) hu
  have hh : GENERAL_HECKE_GRH F.hecke :=
    restrictRH (canonicalGeneralHeckeCover U F) hu
  have hd : REPRESENTED_DEDEKIND_RH F.dedekind :=
    restrictRH (canonicalRepresentedDedekindCover U F) hu
  have hl : REPRESENTED_DEDEKIND_RH literalDedekindFamily :=
    restrictRH (canonicalLiteralDedekindCover U F) hu
  have ha := ALL_FIELD_DEDEKIND_OF_LITERAL P.continuation hl
  have hgal := ALL_FIELD_TO_GALOIS ha
  have hab := GALOIS_TO_ABELIAN hgal
  have hf : FINITE_HECKE_GRH F.finiteHecke :=
    restrictRH (canonicalFiniteHeckeCover U F) hu
  have hn := FINITE_HECKE_TO_NATIVE_ARTIN F.finiteHecke P.nativeArtin P.brauer hf
  have hart := NATIVE_ARTIN_TO_SIGNED_ARTIN F.artin P.nativeArtin P.artinReadout hn
  have hdir := DIRICHLET_GRH_OF_UNIVERSAL_COVER V (canonicalDirichletCover U F) hu
  refine ⟨?_, hn, restrictRH (canonicalOriginalCover U F) hu⟩
  exact {
    universal := hu
    categorical := UNIVERSAL_TO_CATEGORICAL V hu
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
    motivic := restrictRH (canonicalMotivicCover U F) hu
    sharp := hs }

/-- Master is assumed on the explicitly constructed family, not on the
old U. The complete direct covered-family downward route. -/
theorem THE_END_OF_RH_CANONICAL_SEMANTIC
    (U : UniversalCompletedLFamily) (F : RHFamilyData)
    (P : CanonicalDownwardProviders F)
    (h : MASTER_CONJECTURE_SEMANTIC (canonicalDownwardFamily U F)) :
    RHFamilyTreeResults (canonicalDownwardFamily U F) F ∧
      NATIVE_ARTIN_RH P.nativeArtin ∧ UNIVERSAL_RH U :=
  assembleDownwardsCanonical U F P
    (MASTER_SEMANTIC_TO_UNIVERSAL_RH (canonicalDownwardFamily U F) h)
    (MASTER_SEMANTIC_TO_SHARP_AHVRPNT (canonicalDownwardFamily U F) h)

end TheEndOfRH
