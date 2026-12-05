import LanglandsAssembly.SoftATierExactPLSIPositiveSatakeGramReduction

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
open SoftATierExactPLSIPositiveSatakeGramReduction

/-!
# Positive Satake Gram reduction audit

The reduction is always an ordinary theorem argument. Its fields contain only a
selected local index, a nonnegative scale, and a two-sided positive domination
of the Cayley defect. No target RH, Ramanujan, conservation, AHVRPNT, or finite
arithmetic proposition is stored.
-/

/-- An exact Cayley/Satake Gram identity implies the weaker positive reduction. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : CayleySatakeGramRealization A F S) :
    PositiveCayleySatakeGramReduction A F S :=
  positiveReductionOfCayleySatakeGramRealization A F S R

/-- Selected Gram zero loss forces Cayley zero loss. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : PositiveCayleySatakeGramReduction A F S) :
    FamilyPositiveSatakeGramZeroLoss R → FamilyCayleyZeroLoss A F :=
  FAMILY_POSITIVE_SATAKE_GRAM_ZERO_LOSS_TO_CAYLEY_ZERO_LOSS A F S R

/-- Global Ramanujan supplies the selected Gram zero-loss condition. -/
example
    {A : IdentityPackage} {F : LanglandsFamily}
    {V : Type} {S : V → SatakeDatum}
    (R : PositiveCayleySatakeGramReduction A F S) :
    RAMANUJAN_GL S → FamilyPositiveSatakeGramZeroLoss R :=
  RAMANUJAN_GL_TO_FAMILY_POSITIVE_SATAKE_GRAM_ZERO_LOSS R

/-- The minimal positive reduction is sufficient for Ramanujan to imply GrandRH. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : PositiveCayleySatakeGramReduction A F S) :
    RAMANUJAN_GL S → GRAND_RH_PLUS F :=
  RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_POSITIVE_SATAKE_GRAM_REDUCTION
    A F S R

/-- Positive domination implies the qualitative Gram-energy completeness node. -/
example
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : PositiveCayleySatakeGramReduction A F S) :
    SatakeGramEnergyCompleteness F S :=
  gramEnergyCompletenessOfPositiveSatakeGramReduction A F S R

/-- The exact selected master gains GrandRH/Ramanujan equivalence. -/
example
    (M : ExactMasterBridgePackage)
    (R : PositiveCayleySatakeGramReduction
      cayleyIdentities langlandsFamily M.satake) :
    GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake :=
  GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_POSITIVE_SATAKE_GRAM_REDUCTION M R

/-- Finite arithmetic and AHVRPNT formulations join the same equivalence class. -/
example
    (M : ExactMasterBridgePackage)
    (R : PositiveCayleySatakeGramReduction
      cayleyIdentities langlandsFamily M.satake) :
    (FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake) ∧
    (AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake) :=
  ⟨FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL M R,
    AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL M R⟩

/-- Complete minimal positive-reduction atlas. -/
example
    (M : ExactMasterBridgePackage)
    (R : PositiveCayleySatakeGramReduction
      cayleyIdentities langlandsFamily M.satake) :
    (GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake) ∧
    (FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake) ∧
    (AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake) :=
  POSITIVE_SATAKE_GRAM_REDUCTION_EQUIVALENCE_ATLAS M R

#print axioms LanglandsAssembly.SoftATierExactPLSIPositiveSatakeGramReduction.positiveReductionOfCayleySatakeGramRealization
#print axioms LanglandsAssembly.SoftATierExactPLSIPositiveSatakeGramReduction.FAMILY_POSITIVE_SATAKE_GRAM_ZERO_LOSS_TO_CAYLEY_ZERO_LOSS
#print axioms LanglandsAssembly.SoftATierExactPLSIPositiveSatakeGramReduction.RAMANUJAN_GL_TO_FAMILY_POSITIVE_SATAKE_GRAM_ZERO_LOSS
#print axioms LanglandsAssembly.SoftATierExactPLSIPositiveSatakeGramReduction.RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_POSITIVE_SATAKE_GRAM_REDUCTION
#print axioms LanglandsAssembly.SoftATierExactPLSIPositiveSatakeGramReduction.gramEnergyCompletenessOfPositiveSatakeGramReduction
#print axioms LanglandsAssembly.SoftATierExactPLSIPositiveSatakeGramReduction.GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_POSITIVE_SATAKE_GRAM_REDUCTION
#print axioms LanglandsAssembly.SoftATierExactPLSIPositiveSatakeGramReduction.FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL
#print axioms LanglandsAssembly.SoftATierExactPLSIPositiveSatakeGramReduction.AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL
#print axioms LanglandsAssembly.SoftATierExactPLSIPositiveSatakeGramReduction.POSITIVE_SATAKE_GRAM_REDUCTION_EQUIVALENCE_ATLAS

end LanglandsAssembly
