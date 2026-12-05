import LanglandsAssembly.PotentiallyATierableGrandRHClosure
import LanglandsAssembly.UniversalGrandDedekindAxioms

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace PotentiallyATierableUniversalClosure

open ATierGrandRHStructural
open PotentiallyATierableGrandRHClosure

/-!
# Potentially A-Tierable full conditional formal closure

This module extends the already isolated Dedekind-to-Grand positive-reduction
closure to the complete forward chain

`DEDEKIND_RH -> GRAND_RH_PLUS -> UNIVERSAL_RH_PLUS`.

The minimal conditional-formal-closure structure contains only the two forward
constructions actually used by that implication:

* positive Dedekind Cayley reduction into the Grand family;
* Grand-to-Universal Cayley zero-loss transport.

It contains no RH proof and no reverse embedding.  A second structure adds the
two reverse embeddings needed for the stronger equivalence atlas

`UNIVERSAL_RH_PLUS <-> GRAND_RH_PLUS <-> DEDEKIND_RH`.

This separation keeps the exact conditional root weaker than the full atlas and
makes the future A-Tierability obligations individually visible.
-/

/--
Minimal construction data for the conditional implication, parametrized by an
arbitrary Cayley identity package.  No RH assertion is stored as a field.
-/
structure ConditionalFormalClosureConditions (A : IdentityPackage) where
  universalFamily : UniversalCompletedLFamily
  langlandsFamily : LanglandsFamily
  dedekindFamily : DedekindFamily
  positiveDedekindReduction :
    PositiveDedekindCayleyReduction
      A dedekindFamily langlandsFamily
  grandToUniversalTransport :
    GrandToUniversalCayleyTransport
      A langlandsFamily universalFamily

/--
Optional reverse data that upgrades the forward conditional closure to the full
six-node equivalence chain.
-/
structure FullEquivalenceConditions (A : IdentityPackage) where
  forward : ConditionalFormalClosureConditions A
  dedekindSubfamilyEmbedding :
    DedekindSubfamilyEmbedding
      forward.dedekindFamily forward.langlandsFamily
  grandSubfamilyEmbedding :
    GrandSubfamilyEmbedding
      forward.langlandsFamily forward.universalFamily

namespace FullEquivalenceConditions

variable {A : IdentityPackage}

/-- The positive reduction and Dedekind embedding form the Grand/Dedekind bridge. -/
def dedekindGrandBridge
    (C : FullEquivalenceConditions A) :
    DedekindGrandRHCayleyBridge
      A C.forward.dedekindFamily C.forward.langlandsFamily :=
  DEDEKIND_GRAND_RH_CAYLEY_BRIDGE_OF_TRANSPORT_AND_EMBEDDING
    C.forward.positiveDedekindReduction.toCayleyTransport
    C.dedekindSubfamilyEmbedding

/-- The universal transport and Grand embedding form the Universal/Grand bridge. -/
def universalGrandBridge
    (C : FullEquivalenceConditions A) :
    UniversalGrandRHCayleyBridge
      A C.forward.universalFamily C.forward.langlandsFamily :=
  UNIVERSAL_GRAND_RH_CAYLEY_BRIDGE_OF_TRANSPORT_AND_EMBEDDING
    C.forward.grandToUniversalTransport
    C.grandSubfamilyEmbedding

/-- The four bridge constructions assemble the complete six-node chain. -/
def fullEquivalenceChain
    (C : FullEquivalenceConditions A) :
    UniversalGrandDedekindFullEquivalenceChain
      A
      C.forward.universalFamily
      C.forward.langlandsFamily
      C.forward.dedekindFamily :=
  FULL_UNIVERSAL_GRAND_DEDEKIND_EQUIVALENCE_CHAIN_OF_CAYLEY_BRIDGES
    A
    C.forward.universalFamily
    C.forward.langlandsFamily
    C.forward.dedekindFamily
    C.universalGrandBridge
    C.dedekindGrandBridge

end FullEquivalenceConditions

/-- The exact proposition represented by the minimal conditional formal closure. -/
def ConditionalFormalClosure
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A) : Prop :=
  DEDEKIND_RH C.dedekindFamily →
    UNIVERSAL_RH_PLUS C.universalFamily

/-- Dedekind RH reaches GrandRH-plus through the positive-reduction edge. -/
theorem DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FORWARD_CONDITIONS
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    GRAND_RH_PLUS C.langlandsFamily :=
  DEDEKIND_RH_TO_GRAND_RH_PLUS
    C.positiveDedekindReduction hDedekind

/-- GrandRH-plus reaches Universal-RH-plus through the forward Cayley transport. -/
theorem GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS_OF_FORWARD_CONDITIONS
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hGrand : GRAND_RH_PLUS C.langlandsFamily) :
    UNIVERSAL_RH_PLUS C.universalFamily :=
  GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS
    A C.grandToUniversalTransport hGrand

/-- Dedekind RH reaches Universal-RH-plus through the two minimal conditions. -/
theorem DEDEKIND_RH_TO_UNIVERSAL_RH_PLUS_OF_CONDITIONS
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    UNIVERSAL_RH_PLUS C.universalFamily :=
  GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS_OF_FORWARD_CONDITIONS C
    (DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FORWARD_CONDITIONS C hDedekind)

/--
Generic conditional formal closure.  Once this theorem and its exact audit pass
on the assigned native compiler, every unresolved construction is visible in
`C`, while Dedekind RH remains the sole proposition premise of the root.
-/
theorem UNIVERSAL_RH_PLUS_CONDITIONAL_FORMAL_CLOSURE
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A) :
    ConditionalFormalClosure C :=
  DEDEKIND_RH_TO_UNIVERSAL_RH_PLUS_OF_CONDITIONS C

/-- The same minimal closure exposes both derived target nodes. -/
theorem FULL_THREE_NODE_CONDITIONAL_FORMAL_CLOSURE
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    UNIVERSAL_RH_PLUS C.universalFamily ∧
      GRAND_RH_PLUS C.langlandsFamily := by
  have hGrand : GRAND_RH_PLUS C.langlandsFamily :=
    DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FORWARD_CONDITIONS C hDedekind
  exact ⟨GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS_OF_FORWARD_CONDITIONS C hGrand,
    hGrand⟩

/-- The stronger conditions produce Universal-RH-plus iff Dedekind RH. -/
theorem UNIVERSAL_RH_PLUS_IFF_DEDEKIND_RH_OF_FULL_CONDITIONS
    {A : IdentityPackage}
    (C : FullEquivalenceConditions A) :
    UNIVERSAL_RH_PLUS C.forward.universalFamily ↔
      DEDEKIND_RH C.forward.dedekindFamily :=
  UniversalGrandDedekindFullEquivalenceChain.universalRHPlus_iff_dedekindRH
    C.fullEquivalenceChain

/-- The copied A-Tierable Cayley identities used by the selected closure. -/
abbrev cayleyIdentities : IdentityPackage :=
  PotentiallyATierableGrandRHClosure.cayleyIdentities

/--
The sole new forward construction needed above the existing Dedekind-to-Grand
condition package.  No RH endpoint and no reverse embedding is included.
-/
structure PotentiallyATierableUniversalForwardExtension where
  universalFamily : UniversalCompletedLFamily
  grandToUniversalTransport :
    GrandToUniversalCayleyTransport
      cayleyIdentities selectedLanglandsFamily universalFamily

/--
Visible design-stage axiom for the forward Universal extension.  Replacing this
axiom by a construction upgrades the selected conditional root without needing
the reverse-equivalence conditions.
-/
axiom potentiallyATierableUniversalForwardExtension :
  PotentiallyATierableUniversalForwardExtension

/-- The selected universal completed-L family. -/
abbrev selectedUniversalFamily : UniversalCompletedLFamily :=
  potentiallyATierableUniversalForwardExtension.universalFamily

/-- The minimal selected forward-condition object. -/
def selectedConditionalFormalClosureConditions :
    ConditionalFormalClosureConditions cayleyIdentities where
  universalFamily := selectedUniversalFamily
  langlandsFamily := selectedLanglandsFamily
  dedekindFamily := selectedDedekindFamily
  positiveDedekindReduction := actualPositiveDedekindCayleyReduction
  grandToUniversalTransport :=
    potentiallyATierableUniversalForwardExtension.grandToUniversalTransport

/--
Additional potentially A-Tierable reverse embeddings.  These are unnecessary
for the conditional implication and are used only by the full equivalence atlas.
-/
structure PotentiallyATierableReverseEquivalenceExtension where
  dedekindSubfamilyEmbedding :
    DedekindSubfamilyEmbedding
      selectedDedekindFamily selectedLanglandsFamily
  grandSubfamilyEmbedding :
    GrandSubfamilyEmbedding
      selectedLanglandsFamily selectedUniversalFamily

/-- Visible design-stage axiom for the optional reverse-equivalence data. -/
axiom potentiallyATierableReverseEquivalenceExtension :
  PotentiallyATierableReverseEquivalenceExtension

/-- The selected full-equivalence conditions. -/
def selectedFullEquivalenceConditions :
    FullEquivalenceConditions cayleyIdentities where
  forward := selectedConditionalFormalClosureConditions
  dedekindSubfamilyEmbedding :=
    potentiallyATierableReverseEquivalenceExtension.dedekindSubfamilyEmbedding
  grandSubfamilyEmbedding :=
    potentiallyATierableReverseEquivalenceExtension.grandSubfamilyEmbedding

/-- The selected conditional root from Dedekind RH to Universal-RH-plus. -/
theorem POTENTIALLY_A_TIERABLE_DEDEKIND_RH_TO_UNIVERSAL_RH_PLUS
    (hDedekind : DEDEKIND_RH selectedDedekindFamily) :
    UNIVERSAL_RH_PLUS selectedUniversalFamily :=
  DEDEKIND_RH_TO_UNIVERSAL_RH_PLUS_OF_CONDITIONS
    selectedConditionalFormalClosureConditions hDedekind

/-- Exact selected conditional-formal-closure proposition. -/
theorem POTENTIALLY_A_TIERABLE_CONDITIONAL_FORMAL_CLOSURE :
    DEDEKIND_RH selectedDedekindFamily →
      UNIVERSAL_RH_PLUS selectedUniversalFamily :=
  POTENTIALLY_A_TIERABLE_DEDEKIND_RH_TO_UNIVERSAL_RH_PLUS

/-- The selected root simultaneously reaches Grand and Universal RH-plus. -/
theorem POTENTIALLY_A_TIERABLE_FULL_THREE_NODE_CLOSURE :
    DEDEKIND_RH selectedDedekindFamily →
      UNIVERSAL_RH_PLUS selectedUniversalFamily ∧
      GRAND_RH_PLUS selectedLanglandsFamily :=
  FULL_THREE_NODE_CONDITIONAL_FORMAL_CLOSURE
    selectedConditionalFormalClosureConditions

/-- The optional reverse data upgrades the selected root to the six-node chain. -/
theorem POTENTIALLY_A_TIERABLE_FULL_EQUIVALENCE_CHAIN :
    UniversalGrandDedekindFullEquivalenceChain
      cayleyIdentities
      selectedUniversalFamily
      selectedLanglandsFamily
      selectedDedekindFamily :=
  selectedFullEquivalenceConditions.fullEquivalenceChain

/-- All three RH-level nodes are equivalent under the stronger conditions. -/
theorem POTENTIALLY_A_TIERABLE_THREE_NODE_EQUIVALENCE :
    (UNIVERSAL_RH_PLUS selectedUniversalFamily ↔
      GRAND_RH_PLUS selectedLanglandsFamily) ∧
    (GRAND_RH_PLUS selectedLanglandsFamily ↔
      DEDEKIND_RH selectedDedekindFamily) ∧
    (UNIVERSAL_RH_PLUS selectedUniversalFamily ↔
      DEDEKIND_RH selectedDedekindFamily) :=
  UniversalGrandDedekindFullEquivalenceChain.threeNodeComponents
    POTENTIALLY_A_TIERABLE_FULL_EQUIVALENCE_CHAIN

end PotentiallyATierableUniversalClosure
end LanglandsAssembly
