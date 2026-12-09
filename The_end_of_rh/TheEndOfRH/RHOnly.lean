import TheEndOfRH.RHOnlyStatements
import TheEndOfRH.Providers.Coverage
import GrandRH.FromUniversal
import GeneralHeckeGRH.FromGrand
import DedekindRH.FromGrandAndHecke
import GaloisDedekindRH.FromAllFields
import AbelianDedekindRH.FromGalois
import FiniteHeckeGRH.FromRepresentedDedekind
import ArtinRH.FromFiniteHecke
import DirichletGRH.FromAbelianDedekind
import CharacterRH.FromDirichlet
import RiemannHypothesis.FromDirichlet
import MotivicRH.FromUniversal

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- The RH-family endpoints only. No Master or spectral certificate output. -/
structure RHOnlyResults (U : UniversalCompletedLFamily) (F : RHFamilyData) : Prop where
  universal : UNIVERSAL_RH U
  grand : GRAND_RH F.grand
  generalHecke : GENERAL_HECKE_GRH F.hecke
  representedDedekind : REPRESENTED_DEDEKIND_RH F.dedekind
  allFieldDedekind : ALL_FIELD_DEDEKIND_RH
  galoisDedekind : GALOIS_DEDEKIND_RH
  abelianDedekind : ABELIAN_DEDEKIND_RH
  finiteHecke : FINITE_HECKE_GRH F.finiteHecke
  artin : FINITE_IMAGE_ARTIN_RH F.artin
  dirichlet : DIRICHLET_GRH
  character : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → CHARACTER_RH χ
  riemann : CLASSICAL_RH
  motivic : MOTIVIC_RH F.motivic

/-- Strict downward descent from Universal RH. All non-RH inputs are the
existing exact family coverage and arithmetic realization data. Neither
Master nor AHVRPNT is a premise of this theorem. The two arithmetic branches
are Dedekind -> Galois -> abelian -> Dirichlet -> RH and
Dedekind -> finite-order Hecke -> finite-image Artin. -/
theorem RH_DOWNWARDS_CHAIN (U : UniversalCompletedLFamily)
    (F : RHFamilyData) (C : ExactFamilyCoverage U F)
    (hu : UNIVERSAL_RH U) :
    RHOnlyResults U F := by
  have hg := UNIVERSAL_TO_GRAND U F.grand C.grand hu
  have hh := GRAND_TO_GENERAL_HECKE F.grand F.hecke C.hecke hg
  have hd := GENERAL_HECKE_TO_REPRESENTED_DEDEKIND F.hecke F.dedekind C.dedekind hh
  have ha := REPRESENTED_TO_ALL_FIELD_DEDEKIND F.dedekind C.allFields hd
  have hgal := ALL_FIELD_TO_GALOIS ha
  have hab := GALOIS_TO_ABELIAN hgal
  have hfin := DEDEKIND_TO_FINITE_HECKE F.dedekind F.finiteHecke C.classField hd
  have hart := FINITE_HECKE_TO_ARTIN F.finiteHecke F.artin C.brauer hfin
  have hdir := ABELIAN_TO_DIRICHLET C.cyclotomic hab
  exact {
    universal := hu
    grand := hg
    generalHecke := hh
    representedDedekind := hd
    allFieldDedekind := ha
    galoisDedekind := hgal
    abelianDedekind := hab
    finiteHecke := hfin
    artin := hart
    dirichlet := hdir
    character := fun _ _ χ hp => DIRICHLET_TO_CHARACTER hdir χ hp
    riemann := DIRICHLET_TO_RIEMANN hdir
    motivic := UNIVERSAL_TO_MOTIVIC U F.motivic C.motivic hu }

end TheEndOfRH
