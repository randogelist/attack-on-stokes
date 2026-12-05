import LanglandsAssembly.SoftATierUniversalArithmeticClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural
open GrandRHArithmeticSkeleton
open SoftATierUniversalArithmeticClosure

/-!
# Soft A-Tier Universal and arithmetic closure audit

The generic constructor receives project `GRAND_RH_PLUS` as an ordinary Lean
argument.  The selected closure may expose exactly three custom input packages:

* `ATierableProjectEndpointAssembly.projectEndpointAssembly`;
* `SoftATierGrandRHArithmeticClosure.arithmeticBridgePackage`;
* `SoftATierUniversalArithmeticClosure.universalBridgePackage`.

None of those packages stores `GRAND_RH_PLUS`, `UNIVERSAL_RH_PLUS`, arithmetic
`GRAND_RH`, `GRAND_RH_on`, or `FiniteArithmeticBound` as a field.  The target
nodes below must therefore be theorem projections through the visible bridge
conditions rather than separate target axioms.
-/

/-- The selected Universal package contains only family and transport data. -/
example : UniversalBridgePackage :=
  universalBridgePackage

/-- Arbitrary project GrandRH-plus input produces the complete property bundle. -/
example
    (hProject :
      GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily) :
    FormalProperties :=
  formalPropertiesOfProjectGrandRHPlus hProject

/-- The selected proof-carrying property object. -/
example : FormalProperties :=
  formalProperties

/-- Universal RH-plus is a derived selected endpoint. -/
example : UNIVERSAL_RH_PLUS universalFamily :=
  SOFT_A_TIER_UNIVERSAL_RH_PLUS

/-- Universal Cayley zero loss is derived from the same endpoint. -/
example : UniversalCayleyZeroLoss cayleyIdentities universalFamily :=
  SOFT_A_TIER_UNIVERSAL_CAYLEY_ZERO_LOSS

/-- Exact selected project-family properties remain available. -/
example :
    GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyAllSlopeQQRH
      ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyCofinalSlopeQQRH
      ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyCayleyZeroLoss
      cayleyIdentities ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyCayleySaturation
      cayleyIdentities ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyCayleyUnitEnergyPreservation
      cayleyIdentities ATierableProjectEndpointAssembly.projectLanglandsFamily :=
  ⟨formalProperties.projectGrandRHPlus,
    formalProperties.projectAllSlopeQQRH,
    formalProperties.projectCofinalSlopeQQRH,
    formalProperties.projectCayleyZeroLoss,
    formalProperties.projectCayleySaturation,
    formalProperties.projectCayleyUnitEnergyPreservation⟩

/-- Exact selected arithmetic consequences remain available. -/
example :
    GRAND_RH SoftATierGrandRHArithmeticClosure.arithmeticData ∧
    FiniteArithmeticBound SoftATierGrandRHArithmeticClosure.arithmeticData ∧
    GRAND_RH_on SoftATierGrandRHArithmeticClosure.arithmeticUniverse ∧
    PrimeLaguerreIdentity SoftATierGrandRHArithmeticClosure.arithmeticData :=
  ⟨formalProperties.arithmeticGrandRH,
    formalProperties.finiteArithmeticBound,
    formalProperties.allAutomorphicGrandRH,
    formalProperties.primeLaguerreIdentity⟩

/-- The complete project, Universal, and arithmetic capstone. -/
example :
    GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyAllSlopeQQRH
      ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyCofinalSlopeQQRH
      ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyCayleyZeroLoss
      cayleyIdentities ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyCayleySaturation
      cayleyIdentities ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    FamilyCayleyUnitEnergyPreservation
      cayleyIdentities ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    UNIVERSAL_RH_PLUS universalFamily ∧
    UniversalCayleyZeroLoss cayleyIdentities universalFamily ∧
    GRAND_RH SoftATierGrandRHArithmeticClosure.arithmeticData ∧
    FiniteArithmeticBound SoftATierGrandRHArithmeticClosure.arithmeticData ∧
    GRAND_RH_on SoftATierGrandRHArithmeticClosure.arithmeticUniverse ∧
    PrimeLaguerreIdentity SoftATierGrandRHArithmeticClosure.arithmeticData :=
  SOFT_A_TIER_UNIVERSAL_ARITHMETIC_CLOSURE

/-- All three custom packages are visible as one replacement registry. -/
example : Nonempty InputBatch :=
  SOFT_A_TIER_UNIVERSAL_ARITHMETIC_INPUT_BATCH

#print axioms LanglandsAssembly.ATierableProjectEndpointAssembly.projectEndpointAssembly
#print axioms LanglandsAssembly.SoftATierGrandRHArithmeticClosure.arithmeticBridgePackage
#print axioms LanglandsAssembly.SoftATierUniversalArithmeticClosure.universalBridgePackage
#print axioms LanglandsAssembly.SoftATierUniversalArithmeticClosure.formalPropertiesOfProjectGrandRHPlus
#print axioms LanglandsAssembly.SoftATierUniversalArithmeticClosure.formalProperties
#print axioms LanglandsAssembly.SoftATierUniversalArithmeticClosure.SOFT_A_TIER_UNIVERSAL_RH_PLUS
#print axioms LanglandsAssembly.SoftATierUniversalArithmeticClosure.SOFT_A_TIER_UNIVERSAL_CAYLEY_ZERO_LOSS
#print axioms LanglandsAssembly.SoftATierUniversalArithmeticClosure.SOFT_A_TIER_UNIVERSAL_ARITHMETIC_CLOSURE
#print axioms LanglandsAssembly.SoftATierUniversalArithmeticClosure.inputBatch
#print axioms LanglandsAssembly.SoftATierUniversalArithmeticClosure.SOFT_A_TIER_UNIVERSAL_ARITHMETIC_INPUT_BATCH

end LanglandsAssembly
