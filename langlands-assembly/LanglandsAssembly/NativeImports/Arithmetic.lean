import LanglandsAssembly.GrandRHArithmeticSkeleton

/-!
# Strict parameterized Grand-RH arithmetic interface

This module replaces the selected Soft-A arithmetic wrappers by a generic
bridge package and explicit Grand-RH-plus proof.  It declares no bridge axiom
and exports no selected target inhabitant.
-/

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly.NativeImports

open GrandRHArithmeticSkeleton

/-- Explicit arithmetic realization of one Langlands family. -/
structure ArithmeticBridgePackage (F : LanglandsFamily) where
  data : AutomorphicData
  universe : AutomorphicUniverse
  historicalCoverage : HistoricalFamilyCoverage data F
  exactCoverage : ExactAutomorphicCoverage data universe
  equivalenceConditions : EquivalenceConditions data
  primeLaguerreIdentity : PrimeLaguerreIdentity data

/-- Arithmetic consequences carried by an explicit realization. -/
structure ArithmeticFormalProperties
    (F : LanglandsFamily) (P : ArithmeticBridgePackage F) where
  grandRHPlus : GRAND_RH_PLUS F
  arithmeticGrandRH : GRAND_RH P.data
  finiteArithmeticBound : FiniteArithmeticBound P.data
  allAutomorphicGrandRH : GRAND_RH_on P.universe
  primeLaguerreIdentity : PrimeLaguerreIdentity P.data

/-- Generic constructor from an explicit family theorem and explicit bridge
package.  This is the strict replacement for the selected Soft-A arithmetic
consequence object. -/
def arithmeticFormalPropertiesOfGrandRHPlus
    (F : LanglandsFamily) (P : ArithmeticBridgePackage F)
    (hGrand : GRAND_RH_PLUS F) :
    ArithmeticFormalProperties F P := by
  have hArithmetic : GRAND_RH P.data :=
    grandRH_of_historicalFamily P.data F P.historicalCoverage hGrand
  have hFinite : FiniteArithmeticBound P.data :=
    (GRAND_RH_iff_finiteArithmeticBound
      P.data P.equivalenceConditions).1 hArithmetic
  have hAll : GRAND_RH_on P.universe :=
    GRAND_RH_ALL_AUTOMORPHIC_CONDITIONAL
      P.data P.universe P.exactCoverage
      P.equivalenceConditions.forward hFinite
  exact
    { grandRHPlus := hGrand
      arithmeticGrandRH := hArithmetic
      finiteArithmeticBound := hFinite
      allAutomorphicGrandRH := hAll
      primeLaguerreIdentity := P.primeLaguerreIdentity }

/-- Explicit family Grand RH gives the arithmetic Grand-RH node. -/
theorem GRAND_RH_PLUS_TO_ARITHMETIC_GRAND_RH
    (F : LanglandsFamily) (P : ArithmeticBridgePackage F)
    (hGrand : GRAND_RH_PLUS F) :
    GRAND_RH P.data :=
  (arithmeticFormalPropertiesOfGrandRHPlus F P hGrand).arithmeticGrandRH

/-- Explicit family Grand RH gives finite prime-Laguerre control. -/
theorem GRAND_RH_PLUS_TO_FINITE_ARITHMETIC_BOUND
    (F : LanglandsFamily) (P : ArithmeticBridgePackage F)
    (hGrand : GRAND_RH_PLUS F) :
    FiniteArithmeticBound P.data :=
  (arithmeticFormalPropertiesOfGrandRHPlus F P hGrand).finiteArithmeticBound

/-- Explicit family Grand RH and exact coverage give all-universe Grand RH. -/
theorem GRAND_RH_PLUS_TO_ALL_AUTOMORPHIC_GRAND_RH
    (F : LanglandsFamily) (P : ArithmeticBridgePackage F)
    (hGrand : GRAND_RH_PLUS F) :
    GRAND_RH_on P.universe :=
  (arithmeticFormalPropertiesOfGrandRHPlus F P hGrand).allAutomorphicGrandRH

/-- The arithmetic criterion remains equivalent to arithmetic Grand RH under
its explicit analytic equivalence package. -/
theorem ARITHMETIC_GRAND_RH_IFF_FINITE_BOUND
    (F : LanglandsFamily) (P : ArithmeticBridgePackage F) :
    GRAND_RH P.data ↔ FiniteArithmeticBound P.data :=
  GRAND_RH_iff_finiteArithmeticBound P.data P.equivalenceConditions

end LanglandsAssembly.NativeImports
