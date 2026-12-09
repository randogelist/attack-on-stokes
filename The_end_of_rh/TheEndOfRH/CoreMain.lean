import TheEndOfRH.Endpoints
import TheEndOfRH.Implications.MasterSemantic
import TheEndOfRH.Implications.FamilyDescent
import TheEndOfRH.Implications.ArithmeticDescent
import TheEndOfRH.Implications.Riemann

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Every separately declared RH endpoint, plus the two immediate certificate
outputs, for the exact represented families. All-field Dedekind, primitive
Dirichlet GRH and classical RH are literal propositions. -/
structure RHFamilyTreeResults (U : UniversalCompletedLFamily) (F : RHFamilyData) : Prop where
  universal : UNIVERSAL_RH U
  categorical : UNIVERSAL_CATEGORICAL_ENDPOINT U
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
  sharp : SHARP_AHVRPNT

/-- The common downward assembler. Universal RH and sharp reconstruction
are obtained from Master by the callers, never assumed in the final root. -/
theorem assembleDownwards (U : UniversalCompletedLFamily)
    (F : RHFamilyData) (C : ExactFamilyCoverage U F)
    (hu : UNIVERSAL_RH U) (hs : SHARP_AHVRPNT) :
    RHFamilyTreeResults U F := by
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
    categorical := UNIVERSAL_TO_CATEGORICAL U hu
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
    motivic := UNIVERSAL_TO_MOTIVIC U F.motivic C.motivic hu
    sharp := hs }

/-- Independent semantic-root assembly, without importing V39/V40. -/
theorem THE_END_OF_RH_FROM_SEMANTIC_MASTER (U : UniversalCompletedLFamily)
    (F : RHFamilyData) (C : ExactFamilyCoverage U F)
    (h : MASTER_CONJECTURE_SEMANTIC U) : RHFamilyTreeResults U F :=
  assembleDownwards U F C
    (MASTER_SEMANTIC_TO_UNIVERSAL_RH U h)
    (MASTER_SEMANTIC_TO_SHARP_AHVRPNT U h)

end TheEndOfRH
