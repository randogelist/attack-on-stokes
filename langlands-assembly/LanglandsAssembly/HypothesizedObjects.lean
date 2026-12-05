import LanglandsAssembly.ATierableAxiomEndpoints
import LanglandsAssembly.Assembly
import LanglandsAssembly.EndpointConnections

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace Hypothesized

/-!
# Hypothesized endpoint objects

The project input endpoints are now copied and classified in
`ATierableAxiomEndpoints`.  This module preserves the historical public names
while sourcing them from that explicit registry.

The A-Tierable registry contains QQRH, both HVR endpoints, principal AHVR,
principal AHVRPNT, H_XY, the Cayley closure and structural packages, and the
selected-family Dedekind-RH endpoint.  It deliberately excludes
`GRAND_RH_PLUS`, which remains a separate B-Tier target hypothesis only for the
older top-down connection package.
-/

open ATierableAxiomEndpoints

/-- Backward-compatible names for the copied A-Tierable endpoint axioms. -/
abbrev qqrhIdentification : QQRHIdentification :=
  ATierableAxiomEndpoints.qqrhEndpoint

abbrev hvrBernsteinGrowth : HVRBernsteinGrowth :=
  ATierableAxiomEndpoints.hvrBernsteinEndpoint

abbrev hvrPositiveResolvent : HVRPositiveResolvent :=
  ATierableAxiomEndpoints.hvrResolventEndpoint

abbrev principalAHVR : PrincipalAHVR :=
  ATierableAxiomEndpoints.principalAHVREndpoint

abbrev principalAHVRPNT : PrincipalAHVRPNT :=
  ATierableAxiomEndpoints.principalAHVRPNTEndpoint

/-- The copied A-Tierable batch, excluding the GrandRH-plus target. -/
abbrev aTierableAxiomEndpointBatch :
    ATierableAxiomEndpoints.AxiomEndpointBatch :=
  ATierableAxiomEndpoints.endpointBatch

/-- Public witness for the complete copied A-Tierable axiom layer. -/
theorem HYPOTHESIZED_A_TIERABLE_AXIOM_ENDPOINTS :
    Nonempty ATierableAxiomEndpoints.AxiomEndpointBatch :=
  ATierableAxiomEndpoints.A_TIERABLE_AXIOM_ENDPOINT_BATCH

/-- The five historical native endpoints assembled into their existing batch. -/
def nativeEndpointBatch : NativeEndpointBatch where
  qqrh := aTierableAxiomEndpointBatch.qqrh
  hvrBernstein := aTierableAxiomEndpointBatch.hvrBernstein
  hvrResolvent := aTierableAxiomEndpointBatch.hvrResolvent
  principalAHVR := aTierableAxiomEndpointBatch.principalAHVR
  principalAHVRPNT := aTierableAxiomEndpointBatch.principalAHVRPNT

/-- Public proposition-level witness that the historical native batch is available. -/
theorem HYPOTHESIZED_NATIVE_ENDPOINT_BATCH :
    Nonempty NativeEndpointBatch :=
  ⟨nativeEndpointBatch⟩

/-- Install the batch only in the explicitly hypothesized aggregate target. -/
instance standingNativeHypotheses : StandingNativeHypotheses where
  batch := nativeEndpointBatch

/-- The exact copied H_XY theorem package. -/
abbrev hxyAxiomEndpointPackage :
    ATierableAxiomEndpoints.HXYEndpointPackage :=
  aTierableAxiomEndpointBatch.hxy

/-- Public witness for the copied H_XY endpoint. -/
theorem HYPOTHESIZED_HXY_ENDPOINT :
    Nonempty ATierableAxiomEndpoints.HXYEndpointPackage :=
  ⟨hxyAxiomEndpointPackage⟩

/-- The exact copied Cayley RH-equivalence closure package. -/
abbrev cayleyClosureAxiomEndpointPackage :
    ATierableAxiomEndpoints.CayleyClosureEndpointPackage :=
  aTierableAxiomEndpointBatch.cayleyClosure

/-- The exact named Cayley structural package admitted by this assembly. -/
abbrev cayleyAxiomEndpointPackage :
    ATierGrandRHStructural.CayleyAxiomEndpointPackage :=
  aTierableAxiomEndpointBatch.cayleyStructural

/-- The structural identities projected from the registered Cayley package. -/
abbrev cayleyStructuralIdentities :
    ATierGrandRHStructural.IdentityPackage :=
  cayleyAxiomEndpointPackage.endpoint

/-- Public witness for the selected Cayley closure package. -/
theorem HYPOTHESIZED_CAYLEY_CLOSURE_PACKAGE :
    Nonempty ATierableAxiomEndpoints.CayleyClosureEndpointPackage :=
  ⟨cayleyClosureAxiomEndpointPackage⟩

/-- Public witness for the selected Cayley structural package. -/
theorem HYPOTHESIZED_CAYLEY_STRUCTURAL_PACKAGE :
    Nonempty ATierGrandRHStructural.CayleyAxiomEndpointPackage :=
  ⟨cayleyAxiomEndpointPackage⟩

/-- Public witness for the exact Cayley identity endpoint. -/
theorem HYPOTHESIZED_CAYLEY_STRUCTURAL_IDENTITIES :
    Nonempty ATierGrandRHStructural.IdentityPackage :=
  ⟨cayleyStructuralIdentities⟩

/-- Backward-compatible name for the selected Dedekind-RH package. -/
abbrev DedekindRHEndpointPackage :=
  ATierableAxiomEndpoints.DedekindRHAxiomEndpointPackage

abbrev dedekindRHEndpointPackage : DedekindRHEndpointPackage :=
  aTierableAxiomEndpointBatch.dedekindRH

/-- The selected Dedekind family carried by the endpoint hypothesis. -/
abbrev dedekindRHEndpointFamily : DedekindFamily :=
  dedekindRHEndpointPackage.family

/-- Public Dedekind-RH endpoint backed exactly by the copied axiom package. -/
theorem HYPOTHESIZED_DEDEKIND_RH :
    DEDEKIND_RH dedekindRHEndpointFamily :=
  dedekindRHEndpointPackage.endpoint

/-- One selected abstract Langlands family together with the frozen target. -/
structure GrandRHPlusPackage where
  family : LanglandsFamily
  endpoint : GRAND_RH_PLUS family

/-- Separate B-Tier hypothesis supplying one selected family and GrandRH-plus. -/
axiom grandRHPlusPackage : GrandRHPlusPackage

/-- The selected family carried by the explicit GrandRH-plus hypothesis. -/
abbrev grandRHPlusFamily : LanglandsFamily :=
  grandRHPlusPackage.family

/-- Public target theorem backed exactly by `grandRHPlusPackage`. -/
theorem HYPOTHESIZED_GRAND_RH_PLUS :
    GRAND_RH_PLUS grandRHPlusFamily :=
  grandRHPlusPackage.endpoint

/-- Explicit specialization of selected-family GrandRH-plus to literal RH. -/
axiom grandRHPlusRiemannSpecialization :
  GrandRHPlusRiemannSpecialization grandRHPlusFamily

/-- Explicit identification of the selected principal datum with AHVR/AHVRPNT. -/
axiom principalEndpointCompatibility :
  PrincipalEndpointCompatibility nativeEndpointBatch grandRHPlusFamily

/-- The historical native five and selected-family GrandRH-plus target. -/
structure NativeGrandRHPlusBatch where
  native : NativeEndpointBatch
  family : LanglandsFamily
  grandRHPlus : GRAND_RH_PLUS family

/-- Concrete target-backed aggregate for the older top-down closure. -/
def nativeGrandRHPlusBatch : NativeGrandRHPlusBatch where
  native := nativeEndpointBatch
  family := grandRHPlusFamily
  grandRHPlus := HYPOTHESIZED_GRAND_RH_PLUS

/-- Public proposition-level witness for that target-backed aggregate. -/
theorem HYPOTHESIZED_NATIVE_ENDPOINTS_AND_GRAND_RH_PLUS :
    Nonempty NativeGrandRHPlusBatch :=
  ⟨nativeGrandRHPlusBatch⟩

/--
All copied A-Tierable inputs together with the separately marked GrandRH-plus
target.  The nested `aTierable` field keeps the evidence boundary explicit.
-/
structure RegisteredAxiomEndpointBatch where
  aTierable : ATierableAxiomEndpoints.AxiomEndpointBatch
  native : NativeEndpointBatch
  hxy : ATierableAxiomEndpoints.HXYEndpointPackage
  cayleyClosure : ATierableAxiomEndpoints.CayleyClosureEndpointPackage
  cayley : ATierGrandRHStructural.CayleyAxiomEndpointPackage
  langlandsFamily : LanglandsFamily
  grandRHPlus : GRAND_RH_PLUS langlandsFamily
  dedekindFamily : DedekindFamily
  dedekindRH : DEDEKIND_RH dedekindFamily

/-- Complete currently registered input-and-target axiom object. -/
def registeredAxiomEndpointBatch : RegisteredAxiomEndpointBatch where
  aTierable := aTierableAxiomEndpointBatch
  native := nativeEndpointBatch
  hxy := hxyAxiomEndpointPackage
  cayleyClosure := cayleyClosureAxiomEndpointPackage
  cayley := cayleyAxiomEndpointPackage
  langlandsFamily := grandRHPlusFamily
  grandRHPlus := HYPOTHESIZED_GRAND_RH_PLUS
  dedekindFamily := dedekindRHEndpointFamily
  dedekindRH := HYPOTHESIZED_DEDEKIND_RH

/-- Public witness for the complete registered input-and-target object. -/
theorem HYPOTHESIZED_REGISTERED_AXIOM_ENDPOINTS :
    Nonempty RegisteredAxiomEndpointBatch :=
  ⟨registeredAxiomEndpointBatch⟩

/-- Exact input object for the top-down conditional endpoint connection. -/
def connectedEndpointInput : ConnectedEndpointInput grandRHPlusFamily where
  native := nativeEndpointBatch
  grandRHPlus := HYPOTHESIZED_GRAND_RH_PLUS
  specialization := grandRHPlusRiemannSpecialization
  principal := principalEndpointCompatibility

/-- All registered endpoints connected under the explicit conditional bridges. -/
def connectedEndpointConsequences :
    ConnectedEndpointConsequences nativeEndpointBatch grandRHPlusFamily :=
  connectEndpoints connectedEndpointInput

/-- Public proposition-level witness for the connected conditional closure. -/
theorem HYPOTHESIZED_CONNECTED_ENDPOINTS :
    Nonempty
      (ConnectedEndpointConsequences nativeEndpointBatch grandRHPlusFamily) :=
  ⟨connectedEndpointConsequences⟩

end Hypothesized
end LanglandsAssembly
