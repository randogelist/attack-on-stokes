import TheEndOfRH.RHOnly
import UniversalRH.AxiomaticContext
import GeneralHeckeGRH.Axioms
import DedekindRH.Axioms
import FiniteHeckeGRH.Axioms
import ArtinRH.Axioms
import DirichletGRH.Axioms

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.RHAxioms

open LanglandsAssembly
open TheEndOfRH

/-- Assemble the exact existing coverage packet from six provider axioms
on one fixed family, with the remaining coverage components constructed.
No RH, GRH, Master or upward implication is supplied as an axiom. -/
def selectedCoverage : ExactFamilyCoverage selectedUniversal selectedFamilies where
  grand := selectedGrandEmbedding
  hecke := RHAX01_GRAND_HECKE_COVER
  dedekind := RHAX02_HECKE_DEDEKIND_COVER
  allFields := selectedAllFieldCoverage
  classField := RHAX04_CLASS_FIELD_PRODUCT
  brauer := RHAX05_BRAUER_ORDERS
  cyclotomic := RHAX06_CYCLOTOMIC_FACTORIZATION
  motivic := selectedMotivicCover

/-- Conditional RH-only assembly, with Universal RH as the sole RH-level
hypothesis. All descendants are derived by the existing downward spine. -/
theorem RH_DOWNWARDS_CHAIN_OF_AXIOMS
    (h : UNIVERSAL_RH selectedUniversal) :
    RHOnlyResults selectedUniversal selectedFamilies :=
  RH_DOWNWARDS_CHAIN selectedUniversal selectedFamilies selectedCoverage h

end TheEndOfRH.RHAxioms
