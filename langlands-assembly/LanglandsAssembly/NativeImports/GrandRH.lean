import LanglandsAssembly.SoftATierGrandRHClosure

/-!
# Strict parameterized Grand-RH consequence interface

This module replaces selected Soft-A wrappers with theorem roots whose
nonstandard inputs are explicit arguments.  It deliberately exports no
selected endpoint inhabitant and no copied project axiom.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.NativeImports

open ATierGrandRHStructural
open PotentiallyATierableGrandRHClosure

/-- The consequence record exported by the existing formal construction. -/
abbrev GrandRHFormalProperties
    (A : IdentityPackage) (F : LanglandsFamily) :=
  SoftATierGrandRHClosure.FormalProperties A F

/-- Grand-RH-plus supplies every registered structural family consequence.
The Grand-RH proof remains an explicit argument. -/
theorem GRAND_RH_FORMAL_PROPERTIES
    (A : IdentityPackage) {F : LanglandsFamily}
    (hGrand : GRAND_RH_PLUS F) :
    GrandRHFormalProperties A F :=
  SoftATierGrandRHClosure.formalPropertiesOfGrandRHPlus A hGrand

/-- An explicit positive Dedekind-transfer package and an explicit Dedekind-RH
proof supply the same consequence record. -/
theorem DEDEKIND_TO_GRAND_RH_FORMAL_PROPERTIES
    {A : IdentityPackage}
    (C : ConditionalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    GrandRHFormalProperties A C.langlandsFamily :=
  SoftATierGrandRHClosure.formalPropertiesOfConditions C hDedekind

/-- Strict conditional Grand-RH root.  No selected Dedekind inhabitant is
hidden in the declaration. -/
theorem DEDEKIND_TO_GRAND_RH_PLUS
    {A : IdentityPackage}
    (C : ConditionalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    GRAND_RH_PLUS C.langlandsFamily :=
  (DEDEKIND_TO_GRAND_RH_FORMAL_PROPERTIES C hDedekind).grandRHPlus

/-- Direct all-slope consequence from an explicit Grand-RH-plus proof. -/
theorem GRAND_RH_PLUS_TO_ALL_SLOPE_QQRH
    (A : IdentityPackage) {F : LanglandsFamily}
    (hGrand : GRAND_RH_PLUS F) :
    FamilyAllSlopeQQRH F :=
  (GRAND_RH_FORMAL_PROPERTIES A hGrand).allSlopeQQRH

/-- Direct Cayley zero-loss consequence from an explicit Grand-RH-plus proof. -/
theorem GRAND_RH_PLUS_TO_CAYLEY_ZERO_LOSS
    (A : IdentityPackage) {F : LanglandsFamily}
    (hGrand : GRAND_RH_PLUS F) :
    FamilyCayleyZeroLoss A F :=
  (GRAND_RH_FORMAL_PROPERTIES A hGrand).cayleyZeroLoss

end LanglandsAssembly.NativeImports
