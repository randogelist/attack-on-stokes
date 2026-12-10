import Ramanujanse.Spine.AnalyticalExclusion

open Ramanujanse RamanujansPackage MethbokeAddon.EhrenfestObstruction
open scoped ENNReal

#check @Ramanujanse.PHYSICAL_HALF_ENSTROPHY_HAS_DERIV
#check @Ramanujanse.FINITE_MAXIMAL_TAIL_ENSTROPHY_UNBOUNDED
#check @Ramanujanse.TERMINAL_RATE_IFF_UNIT_STOPPED
#check (Ramanujanse.ARITHMETIC_DEFECT_ZERO_IFF_RAMANUJAN :
  ∀ F : RSFamily, arithmeticDefect F = 0 ↔ RAMANUJAN_1_4 F)
#check (Ramanujanse.TERMINAL_INDEX_POS_IFF_UNIT_STOPPED :
  SmoothSlabCalibration → (0 < terminalProductionIndex ↔ StoppedCommutatorBound 1))
#check @Ramanujanse.ANALYTICAL_EXCLUSION_IFF_RAMANUJAN_TO_SSCB
#check (Ramanujanse.RAMANUJAN_TO_STRONG_COMMUTATOR_BOUND_ANALYTICAL_CONDITIONAL :
  ∀ F : RSFamily, SmoothSlabCalibration → AnalyticalExclusion F →
    RAMANUJAN_1_4 F → ∃ nu : ℝ, 0 < nu ∧ StoppedCommutatorBound nu)
#check @Ramanujanse.RAMANUJAN_IMPLIES_NSE_OBSTRUCTION_ANALYTICAL_CONDITIONAL

#print axioms Ramanujanse.FINITE_MAXIMAL_TAIL_ENSTROPHY_UNBOUNDED
#print axioms Ramanujanse.TERMINAL_RATE_IFF_UNIT_STOPPED
#print axioms Ramanujanse.ARITHMETIC_DEFECT_ZERO_IFF_RAMANUJAN
#print axioms Ramanujanse.TERMINAL_INDEX_POS_IFF_UNIT_STOPPED
#print axioms Ramanujanse.ANALYTICAL_EXCLUSION_IFF_RAMANUJAN_TO_SSCB
#print axioms Ramanujanse.RAMANUJAN_TO_STRONG_COMMUTATOR_BOUND_ANALYTICAL_CONDITIONAL
#print axioms Ramanujanse.RAMANUJAN_IMPLIES_NSE_OBSTRUCTION_ANALYTICAL_CONDITIONAL
