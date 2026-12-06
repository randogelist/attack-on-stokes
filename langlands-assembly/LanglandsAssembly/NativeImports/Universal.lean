import LanglandsAssembly.SoftATierUniversalClosure

/-!
# Strict parameterized Universal/Grand consequence interface

The selected Soft-A wrappers are replaced by constructors that take every
cross-family condition and every Dedekind or Grand-RH proof explicitly.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.NativeImports

open ATierGrandRHStructural
open PotentiallyATierableUniversalClosure

/-- The Universal/Grand consequence record exported by the existing generic
construction. -/
abbrev UniversalFormalProperties
    (A : IdentityPackage) (U : UniversalCompletedLFamily)
    (F : LanglandsFamily) :=
  SoftATierUniversalClosure.FormalProperties A U F

/-- Explicit Universal and Grand target proofs supply the complete consequence
record. -/
theorem UNIVERSAL_GRAND_FORMAL_PROPERTIES
    (A : IdentityPackage)
    {U : UniversalCompletedLFamily} {F : LanglandsFamily}
    (hUniversal : UNIVERSAL_RH_PLUS U)
    (hGrand : GRAND_RH_PLUS F) :
    UniversalFormalProperties A U F :=
  SoftATierUniversalClosure.formalPropertiesOfTargets A hUniversal hGrand

/-- Explicit cross-family conditions and an explicit Dedekind-RH proof supply
the complete Universal/Grand consequence record. -/
theorem DEDEKIND_TO_UNIVERSAL_GRAND_FORMAL_PROPERTIES
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    UniversalFormalProperties A C.universalFamily C.langlandsFamily :=
  SoftATierUniversalClosure.formalPropertiesOfConditions C hDedekind

/-- Explicit forward conditions and Grand-RH-plus give Universal-RH-plus. -/
theorem GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hGrand : GRAND_RH_PLUS C.langlandsFamily) :
    UNIVERSAL_RH_PLUS C.universalFamily :=
  PotentiallyATierableUniversalClosure.GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS_OF_FORWARD_CONDITIONS
    C hGrand

/-- Strict conditional Universal-RH root from explicit Dedekind data. -/
theorem DEDEKIND_TO_UNIVERSAL_RH_PLUS
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    UNIVERSAL_RH_PLUS C.universalFamily :=
  (DEDEKIND_TO_UNIVERSAL_GRAND_FORMAL_PROPERTIES C hDedekind).universalRHPlus

/-- The same explicit data also retain the Grand-RH-plus node. -/
theorem DEDEKIND_TO_UNIVERSAL_AND_GRAND_RH_PLUS
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    UNIVERSAL_RH_PLUS C.universalFamily ∧ GRAND_RH_PLUS C.langlandsFamily :=
  let P := DEDEKIND_TO_UNIVERSAL_GRAND_FORMAL_PROPERTIES C hDedekind
  ⟨P.universalRHPlus, P.grand.grandRHPlus⟩

end LanglandsAssembly.NativeImports
