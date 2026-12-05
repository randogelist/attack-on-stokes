import LanglandsAssembly.DedekindGrandRHStrengthening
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

The strengthening layer factors the positive reduction through the minimal
Cayley-transport node and assembles an exact zero-loss equivalence before
returning to the two RH statements.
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

/-- The selected positive reduction factored through the minimal middle node. -/
def dedekindBridgeCayleyTransport :
    DedekindCayleyTransport
      ATierGrandRHStructural.identities
      dedekindBridgeFamily dedekindBridgeLanglandsFamily :=
  dedekindGrandRHBridgePackage.positiveReduction.toCayleyTransport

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

/-- The selected package supplies the exact family/Dedekind zero-loss bridge. -/
theorem HYPOTHESIZED_DEDEKIND_GRAND_RH_CAYLEY_BRIDGE :
    DedekindGrandRHCayleyBridge
      ATierGrandRHStructural.identities
      dedekindBridgeFamily dedekindBridgeLanglandsFamily :=
  DEDEKIND_GRAND_RH_CAYLEY_BRIDGE_OF_TRANSPORT_AND_EMBEDDING
    dedekindBridgeCayleyTransport
    dedekindGrandRHBridgePackage.subfamilyEmbedding

/-- The assembled B-Tier equivalence for the selected families. -/
theorem HYPOTHESIZED_GRAND_RH_PLUS_IFF_DEDEKIND_RH :
    GRAND_RH_PLUS dedekindBridgeLanglandsFamily ↔
      DEDEKIND_RH dedekindBridgeFamily :=
  GRAND_RH_PLUS_IFF_DEDEKIND_RH_OF_CAYLEY_TRANSPORT
    ATierGrandRHStructural.identities
    dedekindBridgeCayleyTransport
    dedekindGrandRHBridgePackage.subfamilyEmbedding

end Hypothesized
end LanglandsAssembly
