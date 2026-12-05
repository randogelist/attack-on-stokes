import LanglandsAssembly.SoftATierExactPLSICayleySatakeGramBridge

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural
open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSISatakeGramEnergy
open SoftATierExactPLSICayleySatakeGramBridge

/-!
# Cayley/Satake Gram bridge audit

The realization below is always an ordinary theorem argument. No selected
inhabitant is introduced. Its fields contain only a selected local index, a
positive scale, and an exact identity between Cayley defect and Satake Gram
energy. No target RH, Ramanujan, conservation, AHVRPNT, or finite-arithmetic
proposition is stored.
-/

/-- The generic positive Gram realization identifies GrandRH-plus with selected
Gram zero loss. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : CayleySatakeGramRealization A F S) :
    GRAND_RH_PLUS F ↔ FamilySatakeGramZeroLoss R :=
  GRAND_RH_PLUS_IFF_FAMILY_SATAKE_GRAM_ZERO_LOSS A F S R

/-- Selected Gram zero loss is exactly selected local Ramanujan. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : CayleySatakeGramRealization A F S) :
    FamilySatakeGramZeroLoss R ↔
      FamilySelectedSatakeRamanujan R :=
  FAMILY_SATAKE_GRAM_ZERO_LOSS_IFF_SELECTED_RAMANUJAN R

/-- Family Cayley zero loss and selected Gram zero loss are the same endpoint. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : CayleySatakeGramRealization A F S) :
    FamilyCayleyZeroLoss A F ↔ FamilySatakeGramZeroLoss R :=
  FAMILY_CAYLEY_ZERO_LOSS_IFF_SATAKE_GRAM_ZERO_LOSS A F S R

/-- The exact identity implies the weaker qualitative Gram completeness. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : CayleySatakeGramRealization A F S) :
    SatakeGramEnergyCompleteness F S :=
  gramEnergyCompletenessOfCayleySatakeGramRealization A F S R

/-- Ramanujan reaches GrandRH-plus through the exact positive Gram identity. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : CayleySatakeGramRealization A F S) :
    RAMANUJAN_GL S → GRAND_RH_PLUS F :=
  RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_CAYLEY_SATAKE_GRAM_REALIZATION
    A F S R

/-- Global PLSI conservation is exactly selected Satake Gram zero loss. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (G : GlobalPLSIAdapter F.nontrivialZero)
    (R : CayleySatakeGramRealization A F S) :
    GlobalConservation G ↔ FamilySatakeGramZeroLoss R :=
  GLOBAL_PLSI_CONSERVATION_IFF_SATAKE_GRAM_ZERO_LOSS A F S G R

/-- The exact selected master gains the full GrandRH/Ramanujan equivalence. -/
example
    (M : ExactMasterBridgePackage)
    (R : CayleySatakeGramRealization
      cayleyIdentities langlandsFamily M.satake) :
    GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake :=
  GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_CAYLEY_SATAKE_GRAM_REALIZATION M R

/-- Finite arithmetic and AHVRPNT formulations join the same equivalence class. -/
example
    (M : ExactMasterBridgePackage)
    (R : CayleySatakeGramRealization
      cayleyIdentities langlandsFamily M.satake) :
    (FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake) ∧
    (AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake) :=
  ⟨FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL M R,
    AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL M R⟩

/-- Complete Cayley/PLSI/Gram/Ramanujan atlas. -/
example
    (M : ExactMasterBridgePackage)
    (R : CayleySatakeGramRealization
      cayleyIdentities langlandsFamily M.satake) :
    (FamilyCayleyZeroLoss cayleyIdentities langlandsFamily ↔
      FamilySatakeGramZeroLoss R) ∧
    (GlobalConservation M.globalAdapter ↔
      FamilySatakeGramZeroLoss R) ∧
    (GRAND_RH_PLUS langlandsFamily ↔
      FamilySelectedSatakeRamanujan R) ∧
    (GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake) ∧
    (FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake) ∧
    (AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake) :=
  CAYLEY_SATAKE_GRAM_EQUIVALENCE_ATLAS M R

#print axioms LanglandsAssembly.SoftATierExactPLSICayleySatakeGramBridge.GRAND_RH_PLUS_IFF_FAMILY_SATAKE_GRAM_ZERO_LOSS
#print axioms LanglandsAssembly.SoftATierExactPLSICayleySatakeGramBridge.FAMILY_SATAKE_GRAM_ZERO_LOSS_IFF_SELECTED_RAMANUJAN
#print axioms LanglandsAssembly.SoftATierExactPLSICayleySatakeGramBridge.FAMILY_CAYLEY_ZERO_LOSS_IFF_SATAKE_GRAM_ZERO_LOSS
#print axioms LanglandsAssembly.SoftATierExactPLSICayleySatakeGramBridge.gramEnergyCompletenessOfCayleySatakeGramRealization
#print axioms LanglandsAssembly.SoftATierExactPLSICayleySatakeGramBridge.RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_CAYLEY_SATAKE_GRAM_REALIZATION
#print axioms LanglandsAssembly.SoftATierExactPLSICayleySatakeGramBridge.GLOBAL_PLSI_CONSERVATION_IFF_SATAKE_GRAM_ZERO_LOSS
#print axioms LanglandsAssembly.SoftATierExactPLSICayleySatakeGramBridge.GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_CAYLEY_SATAKE_GRAM_REALIZATION
#print axioms LanglandsAssembly.SoftATierExactPLSICayleySatakeGramBridge.FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL
#print axioms LanglandsAssembly.SoftATierExactPLSICayleySatakeGramBridge.AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL
#print axioms LanglandsAssembly.SoftATierExactPLSICayleySatakeGramBridge.CAYLEY_SATAKE_GRAM_EQUIVALENCE_ATLAS

end LanglandsAssembly
