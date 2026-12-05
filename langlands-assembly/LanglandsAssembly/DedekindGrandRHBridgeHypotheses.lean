import LanglandsAssembly.HypothesizedObjects

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace Hypothesized

open ATierGrandRHStructural

/-!
# B-Tier Dedekind–GrandRH bridge package

`dedekindRHEndpointPackage` already selects the Dedekind family and supplies the
visible `DEDEKIND_RH` endpoint hypothesis.  This package chooses the Langlands
family and supplies only the two still-open transfer bridges:

* positive Cayley-defect reduction from every Langlands zero to a zero of the
  registered Dedekind family;
* exact zero-preserving embedding of every datum of the registered Dedekind
  family into the selected Langlands family.
-/

structure DedekindGrandRHBridgePackage where
  langlandsFamily : LanglandsFamily
  positiveReduction :
    PositiveDedekindCayleyReduction
      ATierGrandRHStructural.identities
      dedekindRHEndpointFamily langlandsFamily
  subfamilyEmbedding :
    DedekindSubfamilyEmbedding
      dedekindRHEndpointFamily langlandsFamily

/-- The selected B-Tier bridge package. -/
axiom dedekindGrandRHBridgePackage : DedekindGrandRHBridgePackage

abbrev dedekindBridgeLanglandsFamily : LanglandsFamily :=
  dedekindGrandRHBridgePackage.langlandsFamily

/-- The bridge uses exactly the family carried by the registered RH endpoint. -/
abbrev dedekindBridgeFamily : DedekindFamily :=
  dedekindRHEndpointFamily

/-- Dedekind RH implies GrandRH-plus through the explicit positive reduction. -/
theorem HYPOTHESIZED_DEDEKIND_RH_TO_GRAND_RH_PLUS
    (hDedekind : DEDEKIND_RH dedekindBridgeFamily) :
    GRAND_RH_PLUS dedekindBridgeLanglandsFamily :=
  DEDEKIND_RH_TO_GRAND_RH_PLUS
    dedekindGrandRHBridgePackage.positiveReduction hDedekind

/-- The registered Dedekind-RH endpoint closes the forward bridge. -/
theorem HYPOTHESIZED_DEDEKIND_ENDPOINT_TO_GRAND_RH_PLUS :
    GRAND_RH_PLUS dedekindBridgeLanglandsFamily :=
  HYPOTHESIZED_DEDEKIND_RH_TO_GRAND_RH_PLUS
    HYPOTHESIZED_DEDEKIND_RH

/-- GrandRH-plus implies Dedekind RH through the exact subfamily embedding. -/
theorem HYPOTHESIZED_GRAND_RH_PLUS_TO_DEDEKIND_RH
    (hGrand : GRAND_RH_PLUS dedekindBridgeLanglandsFamily) :
    DEDEKIND_RH dedekindBridgeFamily :=
  GRAND_RH_PLUS_TO_DEDEKIND_RH
    dedekindGrandRHBridgePackage.subfamilyEmbedding hGrand

/-- The assembled B-Tier equivalence for the selected families. -/
theorem HYPOTHESIZED_GRAND_RH_PLUS_IFF_DEDEKIND_RH :
    GRAND_RH_PLUS dedekindBridgeLanglandsFamily ↔
      DEDEKIND_RH dedekindBridgeFamily :=
  A_TIER_GRAND_RH_PLUS_IFF_DEDEKIND_RH
    dedekindGrandRHBridgePackage.positiveReduction
    dedekindGrandRHBridgePackage.subfamilyEmbedding

end Hypothesized
end LanglandsAssembly
