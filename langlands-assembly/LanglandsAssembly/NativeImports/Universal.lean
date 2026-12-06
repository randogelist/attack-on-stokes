import LanglandsAssembly.PotentiallyATierableUniversalClosure
import LanglandsAssembly.NativeImports.GrandRH

/-!
# Strict parameterized Universal/Grand consequence interface

This module reconstructs the Universal/Grand consequence record directly from
the lower generic Cayley and cross-family theorems.  It imports no
`SoftATier...` implementation module and keeps every bridge and RH proof
explicit.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.NativeImports

open ATierGrandRHStructural
open PotentiallyATierableUniversalClosure

/-- Universal and Grand formal properties available from explicit target
proofs. -/
structure UniversalFormalProperties
    (A : IdentityPackage) (U : UniversalCompletedLFamily)
    (F : LanglandsFamily) where
  universalRHPlus : UNIVERSAL_RH_PLUS U
  universalCayleyZeroLoss : UniversalCayleyZeroLoss A U
  grand : GrandRHFormalProperties A F

/-- Explicit Universal and Grand target proofs supply the complete consequence
record. -/
theorem UNIVERSAL_GRAND_FORMAL_PROPERTIES
    (A : IdentityPackage)
    {U : UniversalCompletedLFamily} {F : LanglandsFamily}
    (hUniversal : UNIVERSAL_RH_PLUS U)
    (hGrand : GRAND_RH_PLUS F) :
    UniversalFormalProperties A U F where
  universalRHPlus := hUniversal
  universalCayleyZeroLoss :=
    (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss A U).mp hUniversal
  grand := GRAND_RH_FORMAL_PROPERTIES A hGrand

/-- Explicit cross-family conditions and an explicit Dedekind-RH proof supply
the complete Universal/Grand consequence record. -/
theorem DEDEKIND_TO_UNIVERSAL_GRAND_FORMAL_PROPERTIES
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    UniversalFormalProperties A C.universalFamily C.langlandsFamily := by
  have hGrand : GRAND_RH_PLUS C.langlandsFamily :=
    DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FORWARD_CONDITIONS C hDedekind
  have hUniversal : UNIVERSAL_RH_PLUS C.universalFamily :=
    GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS_OF_FORWARD_CONDITIONS C hGrand
  exact UNIVERSAL_GRAND_FORMAL_PROPERTIES A hUniversal hGrand

/-- Explicit forward conditions and Grand-RH-plus give Universal-RH-plus. -/
theorem GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS
    {A : IdentityPackage}
    (C : ConditionalFormalClosureConditions A)
    (hGrand : GRAND_RH_PLUS C.langlandsFamily) :
    UNIVERSAL_RH_PLUS C.universalFamily :=
  GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS_OF_FORWARD_CONDITIONS C hGrand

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
