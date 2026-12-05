import LanglandsAssembly.Assembly

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

example [h : StandingNativeHypotheses] : AllSlopeQQRH :=
  standing_allSlopeQQRH

example [h : StandingNativeHypotheses] : CofinalSlopeQQRH :=
  standing_cofinalSlopeQQRH

example [h : StandingNativeHypotheses] : HVRBernsteinGrowth :=
  standingHVRBernsteinGrowth

example [h : StandingNativeHypotheses] : HVRPositiveResolvent :=
  standingHVRPositiveResolvent

example [h : StandingNativeHypotheses] : PrincipalAHVR :=
  standingPrincipalAHVR

example [h : StandingNativeHypotheses] : PrincipalAHVRPNT :=
  standingPrincipalAHVRPNT

example {F : LanglandsFamily} (input : AssemblyInput F) :
    LANGLANDS_COMPLETION F :=
  QQRH_HVR_AHVR_AHVRPNT_TO_LANGLANDS_COMPLETION input

example {F : LanglandsFamily} (h : LANGLANDS_COMPLETION F) :
    GRAND_RH_PLUS F :=
  LANGLANDS_COMPLETION_TO_GRAND_RH_PLUS h

end LanglandsAssembly
