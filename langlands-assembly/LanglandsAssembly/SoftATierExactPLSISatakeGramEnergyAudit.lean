import LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIRadialCompleteness
open SoftATierExactPLSIBalancedMomentCompleteness
open SoftATierExactPLSIBalancedMomentAmplification
open SoftATierExactPLSISatakeGramEnergy

/-!
# Satake Gram-energy completeness audit

The fixed Gram form and its trace are theorem-level finite-dimensional objects.
The global completeness condition remains an ordinary explicit argument. No
selected inhabitant of it and no RH, Ramanujan, AHVRPNT-exhaustion, or finite
arithmetic target is asserted in this module.
-/

/-- The defect Gram form is positive. -/
example (S : SatakeDatum) (x : Fin S.rank → ℝ) :
    0 ≤ satakeDefectGramForm S x :=
  SATAKE_DEFECT_GRAM_FORM_NONNEG S x

/-- Its coordinate trace is the balanced Satake energy. -/
example (S : SatakeDatum) :
    satakeBalancedEnergy S =
      ∑ j : Fin S.rank,
        satakeDefectGramForm S (satakeCoordinate S j) :=
  SATAKE_BALANCED_ENERGY_EQ_GRAM_TRACE S

/-- Vanishing Gram trace is exactly local Ramanujan. -/
example (S : SatakeDatum) :
    satakeBalancedEnergy S = 0 ↔ SatakeRamanujan S :=
  SATAKE_BALANCED_ENERGY_EQ_ZERO_IFF_RAMANUJAN S

/-- The fixed power-one baseline is also exactly Ramanujan. -/
example (S : SatakeDatum) :
    satakeBalancedPowerMass S 1 = 2 * (S.rank : ℝ) ↔
      SatakeRamanujan S :=
  SATAKE_BALANCED_POWER_MASS_ONE_EQ_BASELINE_IFF_RAMANUJAN S

/-- Gram-energy and arbitrary-power balanced completeness are equivalent. -/
example
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum) :
    SatakeGramEnergyCompleteness F S ↔
      SatakeBalancedMomentCompleteness F S :=
  GRAM_ENERGY_COMPLETENESS_IFF_BALANCED_MOMENT_COMPLETENESS F S

/-- Quantitative radial completeness factors through fixed Gram energy. -/
example
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum) :
    SatakeRadialCompleteness F S →
      SatakeGramEnergyCompleteness F S :=
  RADIAL_COMPLETENESS_TO_GRAM_ENERGY_COMPLETENESS F S

/-- A supplied Gram-energy detector converts Ramanujan into GrandRH-plus. -/
example
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (C : SatakeGramEnergyCompleteness F S) :
    RAMANUJAN_GL S → GRAND_RH_PLUS F :=
  RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_GRAM_ENERGY_COMPLETENESS F S C

/-- The selected exact master gains the GrandRH/Ramanujan equivalence. -/
example
    (M : ExactMasterBridgePackage)
    (C : SatakeGramEnergyCompleteness langlandsFamily M.satake) :
    GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake :=
  GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_GRAM_ENERGY_COMPLETENESS M C

/-- Arithmetic and AHVRPNT formulations join the same equivalence class. -/
example
    (M : ExactMasterBridgePackage)
    (C : SatakeGramEnergyCompleteness langlandsFamily M.satake) :
    (FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake) ∧
    (AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake) :=
  ⟨FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL M C,
    AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL M C⟩

/-- Complete Gram-energy equivalence atlas. -/
example
    (M : ExactMasterBridgePackage)
    (C : SatakeGramEnergyCompleteness langlandsFamily M.satake) :
    (GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake) ∧
    (FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake) ∧
    (AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake) :=
  SATAKE_GRAM_ENERGY_EQUIVALENCE_ATLAS M C

#print axioms LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy.SATAKE_DEFECT_GRAM_FORM_NONNEG
#print axioms LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy.SATAKE_BALANCED_ENERGY_EQ_GRAM_TRACE
#print axioms LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy.SATAKE_BALANCED_ENERGY_EQ_ZERO_IFF_RAMANUJAN
#print axioms LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy.SATAKE_BALANCED_POWER_MASS_ONE_EQ_BASELINE_IFF_RAMANUJAN
#print axioms LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy.GRAM_ENERGY_COMPLETENESS_IFF_BALANCED_MOMENT_COMPLETENESS
#print axioms LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy.RADIAL_COMPLETENESS_TO_GRAM_ENERGY_COMPLETENESS
#print axioms LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy.RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_GRAM_ENERGY_COMPLETENESS
#print axioms LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy.GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_GRAM_ENERGY_COMPLETENESS
#print axioms LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy.FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL
#print axioms LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy.AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL
#print axioms LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy.SATAKE_GRAM_ENERGY_EQUIVALENCE_ATLAS

end LanglandsAssembly
