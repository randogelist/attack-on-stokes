import LanglandsAssembly.HypothesizedObjects

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open Hypothesized

/-- The aggregate target can retrieve the exact five hypothesized objects. -/
example : QQRHIdentification :=
  currentBatch.qqrh

example : HVRBernsteinGrowth :=
  standingHVRBernsteinGrowth

example : HVRPositiveResolvent :=
  standingHVRPositiveResolvent

example : PrincipalAHVR :=
  standingPrincipalAHVR

example : PrincipalAHVRPNT :=
  standingPrincipalAHVRPNT

/-- The hypothesis-backed batch still exposes the QQRH consequences. -/
example : AllSlopeQQRH :=
  standing_allSlopeQQRH

example : CofinalSlopeQQRH :=
  standing_cofinalSlopeQQRH

/-- The selected family exposes the frozen GrandRH-plus endpoint as a hypothesis. -/
example : GRAND_RH_PLUS grandRHPlusFamily :=
  HYPOTHESIZED_GRAND_RH_PLUS

/-- The native five and GrandRH-plus hypothesis are available as one object. -/
example : Nonempty NativeGrandRHPlusBatch :=
  HYPOTHESIZED_NATIVE_ENDPOINTS_AND_GRAND_RH_PLUS

/-- The open Langlands lift remains an explicit argument. -/
example {F : LanglandsFamily}
    (lift : NativeToLanglandsLift nativeEndpointBatch F) :
    LANGLANDS_COMPLETION F := by
  exact lift.build

/-- Completion continues to imply the abstract GrandRH-plus endpoint. -/
example {F : LanglandsFamily}
    (lift : NativeToLanglandsLift nativeEndpointBatch F) :
    GRAND_RH_PLUS F :=
  LANGLANDS_COMPLETION_TO_GRAND_RH_PLUS lift.build

#print axioms LanglandsAssembly.Hypothesized.HYPOTHESIZED_NATIVE_ENDPOINT_BATCH
#print axioms LanglandsAssembly.Hypothesized.HYPOTHESIZED_GRAND_RH_PLUS
#print axioms LanglandsAssembly.Hypothesized.HYPOTHESIZED_NATIVE_ENDPOINTS_AND_GRAND_RH_PLUS

end LanglandsAssembly
