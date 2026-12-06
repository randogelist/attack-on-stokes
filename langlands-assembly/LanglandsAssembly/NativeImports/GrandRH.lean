import LanglandsAssembly.GrandRHEquivalences
import LanglandsAssembly.PotentiallyATierableGrandRHClosure

/-!
# Strict parameterized Grand-RH consequence interface

This module reconstructs the structural consequence record directly from the
lower generic equivalence and Dedekind-transfer theorems.  It imports no
`SoftATier...` implementation module, exports no selected endpoint inhabitant,
and keeps every nonstandard mathematical input explicit.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.NativeImports

open ATierGrandRHStructural
open PotentiallyATierableGrandRHClosure

/-- The family-level formal properties exported once Grand-RH-plus is supplied. -/
structure GrandRHFormalProperties
    (A : IdentityPackage) (F : LanglandsFamily) where
  grandRHPlus : GRAND_RH_PLUS F
  allSlopeQQRH : FamilyAllSlopeQQRH F
  cofinalSlopeQQRH : FamilyCofinalSlopeQQRH F
  cayleyZeroLoss : FamilyCayleyZeroLoss A F
  cayleySaturation : FamilyCayleySaturation A F
  cayleyUnitEnergyPreservation :
    FamilyCayleyUnitEnergyPreservation A F

/-- Grand-RH-plus supplies every registered structural family consequence.
The Grand-RH proof remains an explicit argument. -/
theorem GRAND_RH_FORMAL_PROPERTIES
    (A : IdentityPackage) {F : LanglandsFamily}
    (hGrand : GRAND_RH_PLUS F) :
    GrandRHFormalProperties A F where
  grandRHPlus := hGrand
  allSlopeQQRH :=
    (GRAND_RH_PLUS_iff_familyAllSlopeQQRH A F).mp hGrand
  cofinalSlopeQQRH :=
    (GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH A F).mp hGrand
  cayleyZeroLoss :=
    (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).mp hGrand
  cayleySaturation :=
    (GRAND_RH_PLUS_iff_familyCayleySaturation A F).mp hGrand
  cayleyUnitEnergyPreservation :=
    (GRAND_RH_PLUS_iff_familyCayleyUnitEnergyPreservation A F).mp hGrand

/-- An explicit positive Dedekind-transfer package and an explicit Dedekind-RH
proof supply the same consequence record. -/
theorem DEDEKIND_TO_GRAND_RH_FORMAL_PROPERTIES
    {A : IdentityPackage}
    (C : ConditionalClosureConditions A)
    (hDedekind : DEDEKIND_RH C.dedekindFamily) :
    GrandRHFormalProperties A C.langlandsFamily :=
  GRAND_RH_FORMAL_PROPERTIES A
    (DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_CONDITIONS C hDedekind)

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
