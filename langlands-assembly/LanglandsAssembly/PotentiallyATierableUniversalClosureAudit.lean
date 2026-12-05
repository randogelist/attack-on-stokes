import LanglandsAssembly.PotentiallyATierableUniversalClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural
open PotentiallyATierableUniversalClosure

/-!
# Potentially A-Tierable conditional-formal-closure audit

The generic roots below take every construction condition as an ordinary Lean
argument.  Their theorem-level audit should therefore contain no design-stage
research axiom.

The selected roots project from exactly two visible condition packages:

* `PotentiallyATierableGrandRHClosure.potentiallyATierableConditions`;
* `potentiallyATierableUniversalExtension`.

They may also expose the copied Cayley structural package.  They must not depend
on a `GRAND_RH_PLUS`, `UNIVERSAL_RH_PLUS`, or selected Dedekind-RH inhabitant.
The conditional premise remains visible in the theorem type.
-/

/-- The generic full chain is constructed solely from explicit conditions. -/
example
    (A : IdentityPackage)
    (C : ConditionalFormalClosureConditions A) :
    UniversalGrandDedekindFullEquivalenceChain
      A C.universalFamily C.langlandsFamily C.dedekindFamily :=
  C.fullEquivalenceChain

/-- Generic endpoint equivalence under explicit construction conditions. -/
example
    (A : IdentityPackage)
    (C : ConditionalFormalClosureConditions A) :
    UNIVERSAL_RH_PLUS C.universalFamily ↔
      DEDEKIND_RH C.dedekindFamily :=
  UNIVERSAL_RH_PLUS_IFF_DEDEKIND_RH_OF_CONDITIONS C

/-- The generic conditional formal closure retains Dedekind RH as premise. -/
example
    (A : IdentityPackage)
    (C : ConditionalFormalClosureConditions A) :
    DEDEKIND_RH C.dedekindFamily →
      UNIVERSAL_RH_PLUS C.universalFamily :=
  UNIVERSAL_RH_PLUS_CONDITIONAL_FORMAL_CLOSURE C

/-- Both target nodes are reached from the same explicit premise. -/
example
    (A : IdentityPackage)
    (C : ConditionalFormalClosureConditions A) :
    DEDEKIND_RH C.dedekindFamily →
      UNIVERSAL_RH_PLUS C.universalFamily ∧
      GRAND_RH_PLUS C.langlandsFamily :=
  FULL_THREE_NODE_CONDITIONAL_FORMAL_CLOSURE C

/-- The selected condition object contains no RH proof field. -/
example : ConditionalFormalClosureConditions cayleyIdentities :=
  selectedConditionalFormalClosureConditions

/-- The selected six-node equivalence chain is exposed. -/
example :
    UniversalGrandDedekindFullEquivalenceChain
      cayleyIdentities
      selectedUniversalFamily
      selectedLanglandsFamily
      selectedDedekindFamily :=
  POTENTIALLY_A_TIERABLE_FULL_EQUIVALENCE_CHAIN

/-- All three RH-level equivalence edges are copied from the conditions. -/
example :
    (UNIVERSAL_RH_PLUS selectedUniversalFamily ↔
      GRAND_RH_PLUS selectedLanglandsFamily) ∧
    (GRAND_RH_PLUS selectedLanglandsFamily ↔
      DEDEKIND_RH selectedDedekindFamily) ∧
    (UNIVERSAL_RH_PLUS selectedUniversalFamily ↔
      DEDEKIND_RH selectedDedekindFamily) :=
  POTENTIALLY_A_TIERABLE_THREE_NODE_EQUIVALENCE

/-- Exact selected conditional-formal-closure root. -/
example :
    DEDEKIND_RH selectedDedekindFamily →
      UNIVERSAL_RH_PLUS selectedUniversalFamily :=
  POTENTIALLY_A_TIERABLE_CONDITIONAL_FORMAL_CLOSURE

/-- The root reaches both Grand and Universal RH-plus. -/
example :
    DEDEKIND_RH selectedDedekindFamily →
      UNIVERSAL_RH_PLUS selectedUniversalFamily ∧
      GRAND_RH_PLUS selectedLanglandsFamily :=
  POTENTIALLY_A_TIERABLE_FULL_THREE_NODE_CLOSURE

#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.ConditionalFormalClosureConditions.fullEquivalenceChain
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.UNIVERSAL_RH_PLUS_IFF_DEDEKIND_RH_OF_CONDITIONS
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FULL_CONDITIONS
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.DEDEKIND_RH_TO_UNIVERSAL_RH_PLUS_OF_CONDITIONS
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.UNIVERSAL_RH_PLUS_CONDITIONAL_FORMAL_CLOSURE
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.FULL_THREE_NODE_CONDITIONAL_FORMAL_CLOSURE
#print axioms LanglandsAssembly.PotentiallyATierableGrandRHClosure.potentiallyATierableConditions
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.potentiallyATierableUniversalExtension
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.selectedConditionalFormalClosureConditions
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_FULL_EQUIVALENCE_CHAIN
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_THREE_NODE_EQUIVALENCE
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_CONDITIONAL_FORMAL_CLOSURE
#print axioms LanglandsAssembly.PotentiallyATierableUniversalClosure.POTENTIALLY_A_TIERABLE_FULL_THREE_NODE_CLOSURE

end LanglandsAssembly
