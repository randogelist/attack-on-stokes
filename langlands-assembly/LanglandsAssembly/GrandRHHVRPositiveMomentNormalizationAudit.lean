import LanglandsAssembly.GrandRHHVRPositiveMomentNormalization

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open GrandRHArithmeticSkeleton
open GrandRHNativeCircle
open GrandRHHVRPositiveMomentLift
open GrandRHHVRPositiveMomentNormalization

/-!
# Positive-HVR scalar-normal-form audit

This audit checks that the positive-HVR moment lift factors through the real
unit-interval and unit-disk scalar criteria. No selected automorphic lift or
unit-disk inhabitant is asserted.
-/

example
    (A : AutomorphicData)
    (L : AutomorphicHVRPositiveMomentLift A) :
    AutomorphicRealUnitInterval A :=
  realUnitInterval_of_positiveHVRMomentLift A L

example
    (A : AutomorphicData)
    (L : AutomorphicHVRPositiveMomentLift A) :
    AutomorphicUnitDiskBound A :=
  unitDiskBound_of_positiveHVRMomentLift A L

example
    (A : AutomorphicData)
    (h : AutomorphicUnitDiskBound A) :
    AutomorphicWeightedL2 A :=
  automorphicWeightedL2_of_unitDiskBound A h

#print axioms LanglandsAssembly.GrandRHHVRPositiveMomentNormalization.realUnitInterval_of_positiveHVRMomentLift
#print axioms LanglandsAssembly.GrandRHHVRPositiveMomentNormalization.unitDiskBound_of_positiveHVRMomentLift
#print axioms LanglandsAssembly.GrandRHHVRPositiveMomentNormalization.subexponential_of_unitDiskBound
#print axioms LanglandsAssembly.GrandRHHVRPositiveMomentNormalization.automorphicWeightedL2_of_unitDiskBound
#print axioms LanglandsAssembly.GrandRHHVRPositiveMomentNormalization.GRAND_RH_COMPLETED_FROM_UNIT_DISK_BOUND

end LanglandsAssembly
