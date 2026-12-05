import LanglandsAssembly.PotentiallyATierableUniversalClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural
open PotentiallyATierableGrandRHClosure
open PotentiallyATierableUniversalClosure

/-!
# Potentially A-Tierable conditional-formal-closure audit

The generic conditional root takes every forward construction as an ordinary
Lean argument.  Its theorem-level audit should therefore contain no design-stage
research axiom.

The selected conditional root projects from exactly two visible packages:

* `PotentiallyATierableGrandRHClosure.potentiallyATierableConditions`;
* `potentiallyATierableUniversalForwardExtension`.

The reverse-equivalence package is deliberately absent from that root and is
used only by the full equivalence chain.  None of these selected roots may
depend on a `GRAND_RH_PLUS`, `UNIVERSAL_RH_PLUS`, or selected Dedekind-RH
inhabitant.  Dedekind RH remains visible as the theorem premise.
-/

/-- The generic minimal condition object has only the two forward transfers. -/
example
    (A : IdentityPackage)
    (C : ConditionalFormalClosureConditions A) :
    DEDEKIND_RH C.dedekindFamily →
      UNIVERSAL_RH_PLUS C.universalFamily :=
  UNIVERSAL_RH_PLUS_CONDITIONAL_FORMAL_CLOSURE C

/-- The first forward edge is separately exposed. -/
example
    (A : IdentityPackage)
    (C : ConditionalFormalClosureConditions A) :
    DEDEKIND_RH C.dedekindFamily →
      GRAND_RH_PLUS C.langlandsFamily :=
  DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FORWARD_CONDITIONS C

/-- The second forward edge is separately exposed. -/
example
    (A : IdentityPackage)
    (C : ConditionalFormalClosureConditions A) :
    GRAND_RH_PLUS C.langlandsFamily →
      UNIVERSAL_RH_PLUS C.universalFamily :=
  GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS_OF_FORWARD_CONDITIONS C

/-- Both target nodes are reached from the same explicit premise. -/
example
    (A : IdentityPackage)
    (C : ConditionalFormalClosureConditions A) :
    DEDEKIND_RH C.dedekindFamily →
      UNIVERSAL_RH_PLUS C.universalFamily ∧
      GRAND_RH_PLUS C.langlandsFamily :=
  FULL_THREE_NODE_CONDITIONAL_FORMAL_CLOSURE C

/-- Reverse embeddings upgrade the forward object to the complete chain. -/
example
    (A : IdentityPackage)
    (C : FullEquivalenceConditions A) :
    UniversalGrandDedekindFullEquivalenceChain
      A
      C.forward.universalFamily
      C.forward.langlandsFamily
      C.forward.dedekindFamily :=
  C.fullEquivalenceChain

/-- Generic endpoint equivalence under the stronger explicit conditions. -/
example
    (A : IdentityPackage)
    (C : FullEquivalenceConditions A) :
    UNIVERSAL_RH_PLUS C.forward.universalFamily ↔
      DEDEKIND_RH C.forward.dedekindFamily :=
  UNIVERSAL_RH_PLUS_IFF_DEDEKIND_RH_OF_FULL_CONDITIONS C

/-- The selected minimal condition object contains no RH proof field. -/
example : ConditionalFormalClosureConditions cayleyIdentities :=
  selectedConditionalFormalClosureConditions

/-- Exact selected conditional-formal-closure root. -/
example :
    DEDEKIND_RH selectedDedekindFamily →
      UNIVERSAL_RH_PLUS selectedUniversalFamily :=
  POTENTIALLY_A_TIERABLE_CONDITIONAL_FORMAL_CLOSURE

/-- The selected root reaches both Grand and Universal RH-plus. -/
example :
    DEDEKIND_RH selectedDedekindFamily →
      UNIVERSAL_RH_PLUS selectedUniversalFamily ∧
      GRAND_RH_PLUS selectedLanglandsFamily :=
  POTENTIALLY_A_TIERABLE_FULL_THREE_NODE_CLOSURE

/-- The optional reverse package supplies the selected full conditions. -/
example : FullEquivalenceConditions cayleyIdentities :=
  selectedFullEquivalenceConditions

/-- The selected six-node equivalence chain is exposed separately. -/
example :
    UniversalGrandDedekindFullEquivalenceChain
      cayleyIdentities
      selectedUniversalFamily
      selectedLanglandsFamily
      selectedDedekindFamily :=
  POTENTIALLY_A_TIERABLE_FULL_EQUIVALENCE_CHAIN

/-- All three RH-level equivalence edges are copied from the full conditions. -/
example :
    (UNIVERSAL_RH_PLUS selectedUniversalFamily ↔
      GRAND_RH_PLUS selectedLanglandsFamily) ∧
    (GRAND_RH_PLUS selectedLanglandsFamily ↔
      DEDEKIND_RH selectedDedekindFamily) ∧
    (UNIVERSAL_RH_PLUS selectedUniversalFamily ↔
      DEDEKIND_RH selectedDedekindFamily) :=
  POTENTIALLY_A_TIERABLE_THREE_NODE_EQUIVALENCE

#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FORWARD_CONDITIONS
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS_OF_FORWARD_CONDITIONS
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.DEDEKIND_RH_TO_UNIVERSAL_RH_PLUS_OF_CONDITIONS
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.UNIVERSAL_RH_PLUS_CONDITIONAL_FORMAL_CLOSURE
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.FULL_THREE_NODE_CONDITIONAL_FORMAL_CLOSURE
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.FullEquivalenceConditions.fullEquivalenceChain
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.UNIVERSAL_RH_PLUS_IFF_DEDEKIND_RH_OF_FULL_CONDITIONS
#print axioms LanglandsAssembly.PotentiallyATierableGrandRHClosure.potentiallyATierableConditions
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.potentiallyATierableUniversalForwardExtension
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.selectedConditionalFormalClosureConditions
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_CONDITIONAL_FORMAL_CLOSURE
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_FULL_THREE_NODE_CLOSURE
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.potentiallyATierableReverseEquivalenceExtension
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.selectedFullEquivalenceConditions
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_FULL_EQUIVALENCE_CHAIN
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_THREE_NODE_EQUIVALENCE

end LanglandsAssembly
