import LanglandsAssembly.PotentiallyATierableGrandRHClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural
open PotentiallyATierableGrandRHClosure

/-- The generic closure remains theorem-parametric in all bridge data. -/
example
    (A : IdentityPackage)
    (C : ConditionalClosureConditions A) :
    DEDEKIND_RH C.dedekindFamily →
      GRAND_RH_PLUS C.langlandsFamily :=
  DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_CONDITIONS C

/-- The selected design-stage closure retains Dedekind RH as its premise. -/
example :
    DEDEKIND_RH selectedDedekindFamily →
      GRAND_RH_PLUS selectedLanglandsFamily :=
  POTENTIALLY_A_TIERABLE_SOFT_A_CLOSURE

/-- The target itself is obtained only after a Dedekind-RH argument is supplied. -/
example (hDedekind : DEDEKIND_RH selectedDedekindFamily) :
    GRAND_RH_PLUS selectedLanglandsFamily :=
  POTENTIALLY_A_TIERABLE_DEDEKIND_RH_TO_GRAND_RH_PLUS hDedekind

/-
The generic theorem should expose no design-stage bridge axiom.  The selected
closure should expose the Cayley adapter and the single condition-package axiom,
but not `grandRHPlusPackage` or the registered Dedekind-RH endpoint inhabitant.
-/
#print axioms LanglandsAssembly.PotentiallyATierableGrandRHClosure.DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_CONDITIONS
#print axioms LanglandsAssembly.PotentiallyATierableGrandRHClosure.potentiallyATierableConditions
#print axioms LanglandsAssembly.PotentiallyATierableGrandRHClosure.actualPositiveDedekindCayleyReduction
#print axioms LanglandsAssembly.PotentiallyATierableGrandRHClosure.POTENTIALLY_A_TIERABLE_DEDEKIND_RH_TO_GRAND_RH_PLUS
#print axioms LanglandsAssembly.PotentiallyATierableGrandRHClosure.POTENTIALLY_A_TIERABLE_SOFT_A_CLOSURE

end LanglandsAssembly
