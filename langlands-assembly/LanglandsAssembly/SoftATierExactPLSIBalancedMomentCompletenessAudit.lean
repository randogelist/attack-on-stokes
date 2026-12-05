import LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIRadialCompleteness
open SoftATierExactPLSIBalancedMomentCompleteness

/-!
# Balanced Satake moment completeness audit

The balanced-moment condition and the radial-to-moment amplification lemma are
ordinary theorem arguments.  No selected inhabitant is asserted.  The audit
keeps the elementary local normalization, the reverse GrandRH implication, and
the three equivalence projections separately visible.
-/

/-- Under Ramanujan the balanced mass is exactly its finite-rank baseline. -/
example (S : SatakeDatum) (h : SatakeRamanujan S) (k : ℕ) :
    satakeBalancedPowerMass S k = 2 * (S.rank : ℝ) :=
  SATAKE_BALANCED_POWER_MASS_OF_RAMANUJAN S h k

/-- A supplied balanced-moment detector converts Ramanujan to GrandRH-plus. -/
example
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (C : SatakeBalancedMomentCompleteness F S) :
    RAMANUJAN_GL S → GRAND_RH_PLUS F :=
  RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_BALANCED_MOMENT_COMPLETENESS F S C

/-- Radial completeness factors through one purely local amplification lemma. -/
example
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (C : SatakeRadialCompleteness F S)
    (A : RadialToBalancedMomentAmplification S) :
    SatakeBalancedMomentCompleteness F S :=
  balancedMomentCompletenessOfRadialCompleteness F S C A

/-- GrandRH-plus and Ramanujan become equivalent under balanced completeness. -/
example
    (M : ExactMasterBridgePackage)
    (C : SatakeBalancedMomentCompleteness langlandsFamily M.satake) :
    GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake :=
  GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_BALANCED_MOMENT_COMPLETENESS M C

/-- The arithmetic and AHVRPNT formulations join the same equivalence class. -/
example
    (M : ExactMasterBridgePackage)
    (C : SatakeBalancedMomentCompleteness langlandsFamily M.satake) :
    (FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake) ∧
    (AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake) :=
  ⟨FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL M C,
    AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL M C⟩

/-- Complete balanced-moment equivalence atlas. -/
example
    (M : ExactMasterBridgePackage)
    (C : SatakeBalancedMomentCompleteness langlandsFamily M.satake) :
    (GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake) ∧
    (FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake) ∧
    (AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake) :=
  BALANCED_MOMENT_COMPLETENESS_EQUIVALENCE_ATLAS M C

#print axioms LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness.SATAKE_BALANCED_POWER_MASS_OF_RAMANUJAN
#print axioms LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness.RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_BALANCED_MOMENT_COMPLETENESS
#print axioms LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness.balancedMomentCompletenessOfRadialCompleteness
#print axioms LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness.GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_BALANCED_MOMENT_COMPLETENESS
#print axioms LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness.FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL
#print axioms LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness.AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL
#print axioms LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness.BALANCED_MOMENT_COMPLETENESS_EQUIVALENCE_ATLAS

end LanglandsAssembly
