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
closure to the complete three-node chain

`DEDEKIND_RH -> GRAND_RH_PLUS -> UNIVERSAL_RH_PLUS`.

The generic condition structure contains only bridge constructions.  It does
not contain a proof of Dedekind RH, GrandRH-plus, or Universal-RH-plus.  The
formal root therefore retains Dedekind RH as its sole proposition premise.

The selected design-stage package reuses the existing positive-reduction
condition axiom and adds only the three constructions needed to make both
cross-family bridges reversible:

* Dedekind embeds into Grand;
* Grand embeds into Universal;
* Grand Cayley zero loss transports to Universal Cayley zero loss.

Replacing the two visible condition-package axioms by proved constructions
would leave every theorem statement below unchanged.
-/

/--
All construction data required for the full conditional closure, parametrized
by an arbitrary Cayley identity package.  No RH assertion is stored as a field.
-/
structure ConditionalFormalClosureConditions (A : IdentityPackage) where
  universalFamily : UniversalCompletedLFamily
  langlandsFamily : LanglandsFamily
  dedekindFamily : DedekindFamily
  positiveDedekindReduction :
    PositiveDedekindCayleyReduction
      A dedekindFamily langlandsFamily
  dedekindSubfamilyEmbedding :
    DedekindSubfamilyEmbedding dedekindFamily langlandsFamily
  grandSubfamilyEmbedding :
    GrandSubfamilyEmbedding langlandsFamily universalFamily
  grandToUniversalTransport :
    GrandToUniversalCayleyTransport
      A langlandsFamily universalFamily

namespace ConditionalFormalClosureConditions

variable {A : IdentityPackage}

/-- The positive reduction and Dedekind embedding form the Grand/Dedekind bridge. -/
def dedekindGrandBridge
    (C : ConditionalFormalClosureConditions A) :
    DedekindGrandRHCayleyBridge
      A C.dedekindFamily C.langlandsFamily :=
  DEDEKIND_GRAND_RH_CAYLEY_BRIDGE_OF_TRANSPORT_AND_EMBEDDING
    C.positiveDedekindReduction.toCayleyTransport
    C.dedekindSubfamilyEmbedding

/-- The universal transport and Grand embedding form the Universal/Grand bridge. -/
def universalGrandBridge
    (C : ConditionalFormalClosureConditions A) :
    UniversalGrandRHCayleyBridge
      A C.universalFamily C.langlandsFamily :=
  UNIVERSAL_GRAND_RH_CAYLEY_BRIDGE_OF_TRANSPORT_AND_EMBEDDING
    C.grandToUniversalTransport
    C.grandSubfamilyEmbedding

/-- The bridge constructions assemble the complete six-node equivalence chain. -/
def fullEquivalenceChain
    (C : ConditionalFormalClosureConditions A) :
    UniversalGrandDedekindFullEquivalenceChain
      A C.universalFamily C.langlandsFamily C.dedekindFamily :=
  FULL_UNIVERSAL_GRAND_DEDEKIND_EQUIVALENCE_CHAIN_OF_CAYLEY_BRIDGES
    A C.universalFamily C.langlandsFamily C.dedekindFamily
    C.universalGrandBridge C.dedekindGrandBridge

end ConditionalFormalClosureConditions

/-- The exact proposition represented by the conditional formal closure. -/
def ConditionalFormalClosure
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A) : Prop :=
  DEDEKIND_RH C.dedekindFamily →
    UNIVERSAL_RH_PLUS C.universalFamily

/--
Generic endpoint equivalence under the potentially A-Tierable construction
conditions.  This theorem does not require any RH truth premise.
-/
theorem UNIVERSAL_RH_PLUS_IFF_DEDEKIND_RH_OF_CONDITIONS
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A) :
    UNIVERSAL_RH_PLUS C.universalFamily ↔
      DEDEKIND_RH C.dedekindFamily :=
  UniversalGrandDedekindFullEquivalenceChain.universalRHPlus_iff_dedekindRH
    C.fullEquivalenceChain

/-- Dedekind RH reaches GrandRH-plus through the positive-reduction edge. -/
theorem DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FULL_CONDITIONS
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    GRAND_RH_PLUS C.langlandsFamily :=
  (UniversalGrandDedekindFullEquivalenceChain.grandRHPlus_iff_dedekindRH
    C.fullEquivalenceChain).2 hDedekind

/-- Dedekind RH reaches Universal-RH-plus through both explicit bridges. -/
theorem DEDEKIND_RH_TO_UNIVERSAL_RH_PLUS_OF_CONDITIONS
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    UNIVERSAL_RH_PLUS C.universalFamily :=
  (UNIVERSAL_RH_PLUS_IFF_DEDEKIND_RH_OF_CONDITIONS C).2 hDedekind

/--
Generic conditional formal closure.  Once this theorem and its exact audit pass
on the assigned native compiler, every unresolved item is visible in `C`, while
Dedekind RH remains the sole proposition premise of the root implication.
-/
theorem UNIVERSAL_RH_PLUS_CONDITIONAL_FORMAL_CLOSURE
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A) :
    ConditionalFormalClosure C :=
  DEDEKIND_RH_TO_UNIVERSAL_RH_PLUS_OF_CONDITIONS C

/-- The same closure exposes both derived target nodes simultaneously. -/
theorem FULL_THREE_NODE_CONDITIONAL_FORMAL_CLOSURE
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    UNIVERSAL_RH_PLUS C.universalFamily ∧
      GRAND_RH_PLUS C.langlandsFamily := by
  exact ⟨DEDEKIND_RH_TO_UNIVERSAL_RH_PLUS_OF_CONDITIONS C hDedekind,
    DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FULL_CONDITIONS C hDedekind⟩

/-- The copied A-Tierable Cayley identities used by the selected closure. -/
abbrev cayleyIdentities : IdentityPackage :=
  PotentiallyATierableGrandRHClosure.cayleyIdentities

/--
The extension of the existing Dedekind-to-Grand condition package needed for
full Universal/Grand/Dedekind closure.  No RH endpoint is included.
-/
structure PotentiallyATierableUniversalExtension where
  universalFamily : UniversalCompletedLFamily
  dedekindSubfamilyEmbedding :
    DedekindSubfamilyEmbedding
      selectedDedekindFamily selectedLanglandsFamily
  grandSubfamilyEmbedding :
    GrandSubfamilyEmbedding
      selectedLanglandsFamily universalFamily
  grandToUniversalTransport :
    GrandToUniversalCayleyTransport
      cayleyIdentities selectedLanglandsFamily universalFamily

/--
Visible design-stage axiom for the additional potentially A-Tierable
constructions.  Promotion requires replacing this axiom by an actual
construction for the selected families.
-/
axiom potentiallyATierableUniversalExtension :
  PotentiallyATierableUniversalExtension

/-- The selected universal completed-L family. -/
abbrev selectedUniversalFamily : UniversalCompletedLFamily :=
  potentiallyATierableUniversalExtension.universalFamily

/--
The complete selected condition object.  It combines the already registered
positive Dedekind reduction with the new reversible Universal extension.
-/
def selectedConditionalFormalClosureConditions :
    ConditionalFormalClosureConditions cayleyIdentities where
  universalFamily := selectedUniversalFamily
  langlandsFamily := selectedLanglandsFamily
  dedekindFamily := selectedDedekindFamily
  positiveDedekindReduction := actualPositiveDedekindCayleyReduction
  dedekindSubfamilyEmbedding :=
    potentiallyATierableUniversalExtension.dedekindSubfamilyEmbedding
  grandSubfamilyEmbedding :=
    potentiallyATierableUniversalExtension.grandSubfamilyEmbedding
  grandToUniversalTransport :=
    potentiallyATierableUniversalExtension.grandToUniversalTransport

/-- The full selected six-node equivalence chain under the visible conditions. -/
theorem POTENTIALLY_A_TIERABLE_FULL_EQUIVALENCE_CHAIN :
    UniversalGrandDedekindFullEquivalenceChain
      cayleyIdentities
      selectedUniversalFamily
      selectedLanglandsFamily
      selectedDedekindFamily :=
  selectedConditionalFormalClosureConditions.fullEquivalenceChain

/-- All three RH-level nodes are equivalent under the visible conditions. -/
theorem POTENTIALLY_A_TIERABLE_THREE_NODE_EQUIVALENCE :
    (UNIVERSAL_RH_PLUS selectedUniversalFamily ↔
      GRAND_RH_PLUS selectedLanglandsFamily) ∧
    (GRAND_RH_PLUS selectedLanglandsFamily ↔
      DEDEKIND_RH selectedDedekindFamily) ∧
    (UNIVERSAL_RH_PLUS selectedUniversalFamily ↔
      DEDEKIND_RH selectedDedekindFamily) :=
  UniversalGrandDedekindFullEquivalenceChain.threeNodeComponents
    POTENTIALLY_A_TIERABLE_FULL_EQUIVALENCE_CHAIN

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

end PotentiallyATierableUniversalClosure
end LanglandsAssembly
