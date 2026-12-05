import LanglandsAssembly.DedekindGrandRHBridgeHypotheses

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural
open Hypothesized

/-- The generic forward implication is theorem-parametric in the bridge. -/
example
    (A : IdentityPackage)
    (K : DedekindFamily)
    (F : LanglandsFamily)
    (R : PositiveDedekindCayleyReduction A K F) :
    DEDEKIND_RH K → GRAND_RH_PLUS F :=
  DEDEKIND_RH_TO_GRAND_RH_PLUS R

/-- The generic reverse implication is theorem-parametric in the embedding. -/
example
    (K : DedekindFamily)
    (F : LanglandsFamily)
    (E : DedekindSubfamilyEmbedding K F) :
    GRAND_RH_PLUS F → DEDEKIND_RH K :=
  GRAND_RH_PLUS_TO_DEDEKIND_RH E

/-- The registered Dedekind endpoint is available on the bridge family. -/
example : DEDEKIND_RH dedekindBridgeFamily :=
  HYPOTHESIZED_DEDEKIND_RH

/-- The registered endpoint and positive reduction close GrandRH-plus. -/
example : GRAND_RH_PLUS dedekindBridgeLanglandsFamily :=
  HYPOTHESIZED_DEDEKIND_ENDPOINT_TO_GRAND_RH_PLUS

/-- The selected B-Tier package exposes the full equivalence. -/
example :
    GRAND_RH_PLUS dedekindBridgeLanglandsFamily ↔
      DEDEKIND_RH dedekindBridgeFamily :=
  HYPOTHESIZED_GRAND_RH_PLUS_IFF_DEDEKIND_RH

/- Keep generic, A-Tier-adapted, endpoint, and B-Tier boundaries visible. -/
#print axioms LanglandsAssembly.DEDEKIND_RH_iff_cayleyZeroLoss
#print axioms LanglandsAssembly.DEDEKIND_RH_TO_GRAND_RH_PLUS
#print axioms LanglandsAssembly.GRAND_RH_PLUS_TO_DEDEKIND_RH
#print axioms LanglandsAssembly.GRAND_RH_PLUS_IFF_DEDEKIND_RH
#print axioms LanglandsAssembly.A_TIER_GRAND_RH_PLUS_IFF_DEDEKIND_RH
#print axioms LanglandsAssembly.Hypothesized.HYPOTHESIZED_DEDEKIND_RH
#print axioms LanglandsAssembly.Hypothesized.HYPOTHESIZED_DEDEKIND_ENDPOINT_TO_GRAND_RH_PLUS
#print axioms LanglandsAssembly.Hypothesized.HYPOTHESIZED_GRAND_RH_PLUS_IFF_DEDEKIND_RH

end LanglandsAssembly
