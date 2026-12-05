import LanglandsAssembly.SoftATierExactPLSIRadialCompleteness

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIRadialCompleteness

/-!
# Satake radial completeness audit

The radial completeness condition is an ordinary theorem argument.  This module
asserts no selected inhabitant of it and no RH, Ramanujan, AHVRPNT-exhaustion,
or finite-arithmetic target.
-/

example
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (C : SatakeRadialCompleteness F S) :
    RAMANUJAN_GL S → GRAND_RH_PLUS F :=
  RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_SATAKE_RADIAL_COMPLETENESS F S C

example
    (M : ExactMasterBridgePackage)
    (C : SatakeRadialCompleteness langlandsFamily M.satake) :
    GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake :=
  GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_SATAKE_RADIAL_COMPLETENESS M C

example
    (M : ExactMasterBridgePackage)
    (C : SatakeRadialCompleteness langlandsFamily M.satake) :
    FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake :=
  FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL M C

example
    (M : ExactMasterBridgePackage)
    (C : SatakeRadialCompleteness langlandsFamily M.satake) :
    AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake :=
  AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL M C

#print axioms LanglandsAssembly.SoftATierExactPLSIRadialCompleteness.RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_SATAKE_RADIAL_COMPLETENESS
#print axioms LanglandsAssembly.SoftATierExactPLSIRadialCompleteness.GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_SATAKE_RADIAL_COMPLETENESS
#print axioms LanglandsAssembly.SoftATierExactPLSIRadialCompleteness.FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL
#print axioms LanglandsAssembly.SoftATierExactPLSIRadialCompleteness.AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL

end LanglandsAssembly
