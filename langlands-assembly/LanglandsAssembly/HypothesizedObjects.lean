import LanglandsAssembly.Assembly

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace Hypothesized

/-!
# Hypothesized endpoint objects

The first five declarations are deliberate hypotheses whose result types match
the five native endpoint contracts exported by `NativeEndpoints`. They are not
proofs of those endpoints and remain visible in every axiom audit.

`grandRHPlusPackage` is a separate selected-family hypothesis for the frozen
`GRAND_RH_PLUS` endpoint. It deliberately does not assert `GRAND_RH_PLUS F` for
every arbitrary `LanglandsFamily`.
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

/-- One selected abstract Langlands family together with the frozen endpoint. -/
structure GrandRHPlusPackage where
  family : LanglandsFamily
  endpoint : GRAND_RH_PLUS family

/-- Explicit B-Tier hypothesis supplying one selected family and GrandRH-plus. -/
axiom grandRHPlusPackage : GrandRHPlusPackage

/-- The selected family carried by the explicit GrandRH-plus hypothesis. -/
abbrev grandRHPlusFamily : LanglandsFamily :=
  grandRHPlusPackage.family

/-- Public endpoint theorem backed exactly by `grandRHPlusPackage`. -/
theorem HYPOTHESIZED_GRAND_RH_PLUS :
    GRAND_RH_PLUS grandRHPlusFamily :=
  grandRHPlusPackage.endpoint

/-- The native five and selected-family GrandRH-plus in one compiler-facing object. -/
structure NativeGrandRHPlusBatch where
  native : NativeEndpointBatch
  family : LanglandsFamily
  grandRHPlus : GRAND_RH_PLUS family

/-- Concrete hypothesis-backed aggregate for subsequent conditional closure work. -/
def nativeGrandRHPlusBatch : NativeGrandRHPlusBatch where
  native := nativeEndpointBatch
  family := grandRHPlusFamily
  grandRHPlus := HYPOTHESIZED_GRAND_RH_PLUS

/-- Public proposition-level witness for the complete hypothesis aggregate. -/
theorem HYPOTHESIZED_NATIVE_ENDPOINTS_AND_GRAND_RH_PLUS :
    Nonempty NativeGrandRHPlusBatch :=
  ⟨nativeGrandRHPlusBatch⟩

end Hypothesized
end LanglandsAssembly
