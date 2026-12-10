import Ramanujanse

open Ramanujanse RamanujansPackage MethbokeAddon.EhrenfestObstruction

#check @Ramanujanse.FIXED_LEVELS_IFF_EXISTS_STOPPED
#check @Ramanujanse.PHYSICAL_BARRIER_IFF_DRIFT
#check @Ramanujanse.FIXED_LEVELS_OF_WEIGHTED_BARRIER
#check (Ramanujanse.RAMANUJAN_TO_STRONG_COMMUTATOR_BOUND_CONDITIONAL :
  ∀ F : RSFamily, NativeBarrierProvider F →
    RAMANUJAN_1_4 F → ∃ ν : ℝ, 0 < ν ∧ StoppedCommutatorBound ν)
#check @Ramanujanse.RAMANUJAN_IMPLIES_NSE_OBSTRUCTION_CONDITIONAL

#print axioms Ramanujanse.FIXED_LEVELS_IFF_EXISTS_STOPPED
#print axioms Ramanujanse.PHYSICAL_BARRIER_IFF_DRIFT
#print axioms Ramanujanse.FIXED_LEVELS_OF_WEIGHTED_BARRIER
#print axioms Ramanujanse.RAMANUJAN_TO_STRONG_COMMUTATOR_BOUND_CONDITIONAL
#print axioms Ramanujanse.RAMANUJAN_IMPLIES_NSE_OBSTRUCTION_CONDITIONAL
