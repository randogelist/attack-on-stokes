import DedekindRH.ResearchAxiom
import DedekindRH.DownwardsFromRoot
import FiniteHeckeGRH.Axioms
import ArtinRH.Axioms
import DirichletGRH.Axioms

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.ResearchAxioms

open LanglandsAssembly
open TheEndOfRH

open TheEndOfRH.RHAxioms

/-- These two literal restrictions require no new provider axiom. -/
theorem RE_DEDEKIND_RH_TO_GALOIS :
    GALOIS_DEDEKIND_RH :=
  ALL_FIELD_TO_GALOIS RE_DEDEKIND_RH

theorem RE_DEDEKIND_RH_TO_ABELIAN :
    ABELIAN_DEDEKIND_RH :=
  GALOIS_TO_ABELIAN RE_DEDEKIND_RH_TO_GALOIS

/-- The prior analytic continuation input is derived from the new root;
the old RHAX03 remains unchanged for the original Universal-root chain. -/
theorem RE_DEDEKIND_CONTINUATIONS :
    AllDedekindContinuationsExist :=
  ALL_FIELD_DEDEKIND_TO_CONTINUATIONS RE_DEDEKIND_RH

/-- The entire lower branch has no explicit hypothesis in the extended
research theory. Its new root is RE_DEDEKIND_RH; its other selected-data
and arithmetic inputs are the existing RHAX00, RHAX04, RHAX05, RHAX06.
No Universal RH or Master proof is consumed. -/
theorem RE_DEDEKIND_RH_DOWNWARDS_CLOSURE :
    DedekindDownstreamResults selectedFamilies.finiteHecke selectedFamilies.artin :=
  DEDEKIND_DOWNWARDS_CHAIN selectedFamilies.finiteHecke selectedFamilies.artin
    RHAX04_CLASS_FIELD_PRODUCT RHAX05_BRAUER_ORDERS
    RHAX06_CYCLOTOMIC_FACTORIZATION RE_DEDEKIND_RH

/-- Ordinary RH, relative to the admitted Dedekind root and the existing
cyclotomic factorization provider. No upper-family RH is used. -/
theorem RE_DEDEKIND_RH_TO_CLASSICAL_RH : CLASSICAL_RH :=
  DIRICHLET_TO_RIEMANN
    (ABELIAN_TO_DIRICHLET RHAX06_CYCLOTOMIC_FACTORIZATION
      RE_DEDEKIND_RH_TO_ABELIAN)

end TheEndOfRH.ResearchAxioms
