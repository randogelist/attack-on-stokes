import LanglandsAssembly.Assembly

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace Hypothesized

/-!
# Hypothesized native endpoint objects

These five declarations are deliberate hypotheses whose result types match the
five native endpoint contracts exported by `NativeEndpoints`.  They are not
proofs of those endpoints and must remain visible in every axiom audit.
-/

axiom qqrhIdentification : QQRHIdentification

axiom hvrBernsteinGrowth : HVRBernsteinGrowth

axiom hvrPositiveResolvent : HVRPositiveResolvent

axiom principalAHVR : PrincipalAHVR

axiom principalAHVRPNT : PrincipalAHVRPNT

/-- The five hypothesized endpoints assembled into the compiler-facing batch. -/
def nativeEndpointBatch : NativeEndpointBatch where
  qqrh := qqrhIdentification
  hvrBernstein := hvrBernsteinGrowth
  hvrResolvent := hvrPositiveResolvent
  principalAHVR := principalAHVR
  principalAHVRPNT := principalAHVRPNT

/-- Public proposition-level witness that the hypothesized batch is available. -/
theorem HYPOTHESIZED_NATIVE_ENDPOINT_BATCH :
    Nonempty NativeEndpointBatch :=
  ⟨nativeEndpointBatch⟩

/-- Install the batch only in the explicitly hypothesized aggregate target. -/
instance standingNativeHypotheses : StandingNativeHypotheses where
  batch := nativeEndpointBatch

end Hypothesized
end LanglandsAssembly
