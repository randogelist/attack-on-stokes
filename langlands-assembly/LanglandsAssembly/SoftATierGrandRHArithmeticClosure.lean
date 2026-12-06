import LanglandsAssembly.ATierableProjectEndpointAssembly
import LanglandsAssembly.NativeImports.Arithmetic

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierGrandRHArithmeticClosure

open GrandRHArithmeticSkeleton

/-!
# Legacy selected Grand-RH arithmetic compatibility surface

The generic arithmetic realization and consequence constructor now live in
`NativeImports.Arithmetic`.  This module retains the historical selected
bridge-package axiom, its L² atlas extension, and the selected theorem names.
-/

/-- Selected arithmetic bridge data plus the historical L²/Hardy/Gram/Jensen
atlas conditions.  No RH-level proposition or finite arithmetic bound is a
field. -/
structure ArithmeticBridgePackage where
  strict :
    NativeImports.ArithmeticBridgePackage
      ATierableProjectEndpointAssembly.projectLanglandsFamily
  atlasConditions : L2AtlasConditions strict.data

/-- Historical selected arithmetic bridge package. -/
axiom arithmeticBridgePackage : ArithmeticBridgePackage

/-- Exact selected automorphic data and universal category projections. -/
abbrev arithmeticData : AutomorphicData :=
  arithmeticBridgePackage.strict.data

abbrev arithmeticUniverse : AutomorphicUniverse :=
  arithmeticBridgePackage.strict.universe

/-- The selected strict arithmetic consequence object. -/
abbrev ArithmeticFormalProperties :=
  NativeImports.ArithmeticFormalProperties
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    arithmeticBridgePackage.strict

/-- The selected consequence bundle routed through the strict constructor. -/
def arithmeticFormalProperties : ArithmeticFormalProperties :=
  NativeImports.arithmeticFormalPropertiesOfGrandRHPlus
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    arithmeticBridgePackage.strict
    ATierableProjectEndpointAssembly.A_TIERABLE_PROJECT_GRAND_RH_PLUS

/-- The selected explicit Euler-product/Laguerre identity. -/
theorem SOFT_A_TIER_PRIME_LAGUERRE_IDENTITY :
    PrimeLaguerreIdentity arithmeticData :=
  arithmeticFormalProperties.primeLaguerreIdentity

/-- Selected project Grand-RH-plus transported to the arithmetic skeleton. -/
theorem SOFT_A_TIER_ARITHMETIC_GRAND_RH :
    GRAND_RH arithmeticData :=
  arithmeticFormalProperties.arithmeticGrandRH

/-- Selected finite prime-Laguerre bound. -/
theorem SOFT_A_TIER_FINITE_ARITHMETIC_BOUND :
    FiniteArithmeticBound arithmeticData :=
  arithmeticFormalProperties.finiteArithmeticBound

/-- Exact selected finite-arithmetic equivalence. -/
theorem SOFT_A_TIER_GRAND_RH_IFF_FINITE_ARITHMETIC_BOUND :
    GRAND_RH arithmeticData ↔ FiniteArithmeticBound arithmeticData :=
  NativeImports.ARITHMETIC_GRAND_RH_IFF_FINITE_BOUND
    ATierableProjectEndpointAssembly.projectLanglandsFamily
    arithmeticBridgePackage.strict

/-- Exact coverage promotes the selected finite arithmetic closure to the
supplied universal automorphic category. -/
theorem SOFT_A_TIER_ALL_AUTOMORPHIC_GRAND_RH :
    GRAND_RH_on arithmeticUniverse :=
  arithmeticFormalProperties.allAutomorphicGrandRH

/-- Complete arithmetic equivalence atlas at the selected automorphic data. -/
theorem SOFT_A_TIER_ARITHMETIC_EQUIVALENCE_ATLAS :
    (GRAND_RH arithmeticData ↔
      ∀ D : arithmeticData.Datum, InverseEnergyAt arithmeticData D) ∧
    (GRAND_RH arithmeticData ↔
      ∀ D : arithmeticData.Datum, HardyApproximationAt arithmeticData D) ∧
    (GRAND_RH arithmeticData ↔
      ∀ D : arithmeticData.Datum, GramClosureAt arithmeticData D) ∧
    (GRAND_RH arithmeticData ↔
      ∀ D : arithmeticData.Datum, JensenClosureAt arithmeticData D) ∧
    (GRAND_RH arithmeticData ↔ FiniteArithmeticBound arithmeticData) :=
  GRAND_RH_ARITHMETIC_ATLAS
    arithmeticData
    arithmeticBridgePackage.strict.equivalenceConditions
    arithmeticBridgePackage.atlasConditions

/-- Historical proposition-level capstone. -/
theorem SOFT_A_TIER_GRAND_RH_ARITHMETIC_CLOSURE :
    GRAND_RH_PLUS ATierableProjectEndpointAssembly.projectLanglandsFamily ∧
    GRAND_RH arithmeticData ∧
    FiniteArithmeticBound arithmeticData ∧
    GRAND_RH_on arithmeticUniverse ∧
    PrimeLaguerreIdentity arithmeticData :=
  ⟨arithmeticFormalProperties.grandRHPlus,
    arithmeticFormalProperties.arithmeticGrandRH,
    arithmeticFormalProperties.finiteArithmeticBound,
    arithmeticFormalProperties.allAutomorphicGrandRH,
    arithmeticFormalProperties.primeLaguerreIdentity⟩

end SoftATierGrandRHArithmeticClosure
end LanglandsAssembly
