import LanglandsAssembly.NativeEndpoints

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

/--
An explicit typeclass assumption for downstream B-Tier assembly.
No global instance is supplied in this package.
-/
class StandingNativeHypotheses where
  batch : NativeEndpointBatch

/-- Retrieve the standing batch only when it has been supplied as an assumption. -/
def currentBatch [h : StandingNativeHypotheses] : NativeEndpointBatch :=
  h.batch

theorem standing_allSlopeQQRH [h : StandingNativeHypotheses] :
    AllSlopeQQRH :=
  h.batch.qqrh.allSlope

theorem standing_cofinalSlopeQQRH [h : StandingNativeHypotheses] :
    CofinalSlopeQQRH :=
  h.batch.qqrh.cofinalSlope

def standingHVRBernsteinGrowth [h : StandingNativeHypotheses] :
    HVRBernsteinGrowth :=
  h.batch.hvrBernstein

def standingHVRPositiveResolvent [h : StandingNativeHypotheses] :
    HVRPositiveResolvent :=
  h.batch.hvrResolvent

def standingPrincipalAHVR [h : StandingNativeHypotheses] :
    PrincipalAHVR :=
  h.batch.principalAHVR

def standingPrincipalAHVRPNT [h : StandingNativeHypotheses] :
    PrincipalAHVRPNT :=
  h.batch.principalAHVRPNT

end LanglandsAssembly
