import Ramanujanse.Spine.AN02Calibration

open Ramanujanse RamanujansPackage MethbokeAddon.EhrenfestObstruction

#check @Ramanujanse.AN02_TAIL_NORM
#check @Ramanujanse.AN02_CANONICAL_ERROR_DIFFERENTIAL_INEQUALITY
#check @Ramanujanse.AN02_CANONICAL_ERROR_RATE
#check @Ramanujanse.AN02_FINITE_H4_INVERSE
#check @Ramanujanse.AN02_FRONT_H4_COEFFICIENT_ERROR
#check @Ramanujanse.AN02_JET_INTEGRAL_UNIFORM
#check (Ramanujanse.SMOOTH_SLAB_CALIBRATION : SmoothSlabCalibration)
#check (Ramanujanse.RAMANUJAN_TO_STRONG_COMMUTATOR_BOUND_ANALYTICAL_CALIBRATED :
  ∀ F : RSFamily, AnalyticalExclusion F → RAMANUJAN_1_4 F →
    ∃ nu : ℝ, 0 < nu ∧ StoppedCommutatorBound nu)

#print axioms Ramanujanse.AN02_CANONICAL_ERROR_RATE
#print axioms Ramanujanse.AN02_FRONT_H4_COEFFICIENT_ERROR
#print axioms Ramanujanse.AN02_JET_INTEGRAL_UNIFORM
#print axioms Ramanujanse.SMOOTH_SLAB_CALIBRATION
#print axioms Ramanujanse.RAMANUJAN_TO_STRONG_COMMUTATOR_BOUND_ANALYTICAL_CALIBRATED
