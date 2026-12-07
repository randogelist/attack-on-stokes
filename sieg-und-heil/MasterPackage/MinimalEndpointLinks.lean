import MasterPackage.AXOnePointLinkV2
import MasterPackage.AXTwinLink

set_option autoImplicit false
noncomputable section

namespace MasterPackage.MinimalEndpointLinks

open LanglandsAssembly
open AttackOnTPC
open AttackOnTPC.ConjecturalClosure
open SectorIdentity

/-!
# Minimal endpoint links

The existing registered one-point and twin wrappers mention the complete
`REGISTERED_AX_INPUTS` bundle.  That is convenient for the public front door,
but it causes their dependency readout to include every field used to construct
that ten-field bundle.

This module factors the two actual links through only the endpoint objects they
consume:

* one principal AHVRPNT endpoint, used solely as the modulus-one anchor of a
  character-wise family;
* one HVR Bernstein endpoint, used by the exact TPC/Bernstein coordinate link.

The generic theorems below are endpoint-parametric.  The direct registered
wrappers instantiate only the corresponding visible endpoint axiom.
-/

/-- A character-wise sharp AHVRPNT family anchored at one explicit principal endpoint. -/
structure PrincipalCharacterwiseLiftTo
    (P : ATierableAxiomEndpoints.PrincipalAHVRPNTEndpoint) where
  family :
    AHVRPNTATierToSharp.CharacterwiseSharpAHVRPNTEndpoint
  principal_anchor :
    family.endpoint
        1
        (1 : DirichletCharacter ℂ 1)
        (DirichletCharacter.isPrimitive_one_level_one (R := ℂ)) =
      P

abbrev OnePointLiftTo
    (P : ATierableAxiomEndpoints.PrincipalAHVRPNTEndpoint) : Prop :=
  Nonempty (PrincipalCharacterwiseLiftTo P)

/-- Any anchored character-wise family closes the one-point sector for any AX bundle. -/
theorem ONE_POINT_OF_CHARACTERWISE_LIFT_TO
    (U : UniversalCompletedLFamily)
    (AX : AXInputs)
    (P : ATierableAxiomEndpoints.PrincipalAHVRPNTEndpoint)
    (h : OnePointLiftTo P) :
    AHVRSectorStatement U AX .onePoint := by
  rcases h with ⟨L⟩
  change AHVRPNTATierToSharp.SharpLiftConditions
  exact ⟨L.family⟩

/-- Minimal exact-coordinate packet for one HVR Bernstein endpoint. -/
structure TwinBernsteinIdentificationTo
    (A : ℕ → ℝ)
    (B : ATierableAxiomEndpoints.HVRBernsteinEndpoint) : Prop where
  exactRatioReadout :
    TraceReceiver.ExactRatioReadout A
  bernstein :
    BernsteinMomentIdentification A B

/-- The twin sector is exactly the Bernstein radius-one edge at the supplied endpoint. -/
theorem TWIN_IFF_HVR_BERNSTEIN_TO
    (U : UniversalCompletedLFamily)
    (AX : AXInputs)
    (A : ℕ → ℝ)
    (B : ATierableAxiomEndpoints.HVRBernsteinEndpoint)
    (I : TwinBernsteinIdentificationTo A B) :
    AHVRSectorStatement U AX .twinPair ↔
      BernsteinRadiusOne B := by
  change AttackOnTPC.GPTailFloor ↔ BernsteinRadiusOne B
  exact
    AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.symm.trans
      (TPC_IFF_BERNSTEIN_RADIUS_ONE
        A I.exactRatioReadout B I.bernstein)

/-- The supplied Bernstein radius-one edge closes the twin sector. -/
theorem TWIN_OF_HVR_BERNSTEIN_TO
    (U : UniversalCompletedLFamily)
    (AX : AXInputs)
    (A : ℕ → ℝ)
    (B : ATierableAxiomEndpoints.HVRBernsteinEndpoint)
    (I : TwinBernsteinIdentificationTo A B)
    (h : BernsteinRadiusOne B) :
    AHVRSectorStatement U AX .twinPair :=
  (TWIN_IFF_HVR_BERNSTEIN_TO U AX A B I).mpr h

/-- Direct principal endpoint, without routing through the complete AX batch. -/
abbrev REGISTERED_PRINCIPAL_AHVRPNT_DIRECT :
    ATierableAxiomEndpoints.PrincipalAHVRPNTEndpoint :=
  ATierableAxiomEndpoints.principalAHVRPNTEndpoint

/-- Direct Bernstein endpoint, without routing through the complete AX batch. -/
abbrev REGISTERED_HVR_BERNSTEIN_DIRECT :
    ATierableAxiomEndpoints.HVRBernsteinEndpoint :=
  ATierableAxiomEndpoints.hvrBernsteinEndpoint

abbrev RegisteredOnePointLiftDirect : Prop :=
  OnePointLiftTo REGISTERED_PRINCIPAL_AHVRPNT_DIRECT

abbrev RegisteredTwinBernsteinIdentificationDirect
    (A : ℕ → ℝ) : Prop :=
  TwinBernsteinIdentificationTo A REGISTERED_HVR_BERNSTEIN_DIRECT

abbrev REGISTERED_HVR_BERNSTEIN_EDGE_DIRECT : Prop :=
  BernsteinRadiusOne REGISTERED_HVR_BERNSTEIN_DIRECT

/-- Direct registered one-point wrapper; only the principal endpoint enters its type. -/
theorem REGISTERED_ONE_POINT_DIRECT
    (U : UniversalCompletedLFamily)
    (AX : AXInputs)
    (h : RegisteredOnePointLiftDirect) :
    AHVRSectorStatement U AX .onePoint :=
  ONE_POINT_OF_CHARACTERWISE_LIFT_TO
    U AX REGISTERED_PRINCIPAL_AHVRPNT_DIRECT h

/-- Direct registered twin wrapper; only the Bernstein endpoint enters its type. -/
theorem REGISTERED_TWIN_DIRECT
    (U : UniversalCompletedLFamily)
    (AX : AXInputs)
    (A : ℕ → ℝ)
    (I : RegisteredTwinBernsteinIdentificationDirect A)
    (h : REGISTERED_HVR_BERNSTEIN_EDGE_DIRECT) :
    AHVRSectorStatement U AX .twinPair :=
  TWIN_OF_HVR_BERNSTEIN_TO
    U AX A REGISTERED_HVR_BERNSTEIN_DIRECT I h

/-- The two registered links as one minimal packet. -/
structure MinimalRegisteredLinkPacket
    (A : ℕ → ℝ) : Prop where
  onePointLift :
    RegisteredOnePointLiftDirect
  twinIdentification :
    RegisteredTwinBernsteinIdentificationDirect A
  twinEdge :
    REGISTERED_HVR_BERNSTEIN_EDGE_DIRECT

/-- The minimal registered packet closes exactly the one-point and twin sectors. -/
theorem MINIMAL_REGISTERED_LINK_PACKET_CLOSES
    (U : UniversalCompletedLFamily)
    (AX : AXInputs)
    (A : ℕ → ℝ)
    (P : MinimalRegisteredLinkPacket A) :
    AHVRSectorStatement U AX .onePoint ∧
      AHVRSectorStatement U AX .twinPair := by
  exact
    ⟨REGISTERED_ONE_POINT_DIRECT U AX P.onePointLift,
      REGISTERED_TWIN_DIRECT U AX A P.twinIdentification P.twinEdge⟩

#print axioms MasterPackage.MinimalEndpointLinks.ONE_POINT_OF_CHARACTERWISE_LIFT_TO
#print axioms MasterPackage.MinimalEndpointLinks.TWIN_IFF_HVR_BERNSTEIN_TO
#print axioms MasterPackage.MinimalEndpointLinks.REGISTERED_ONE_POINT_DIRECT
#print axioms MasterPackage.MinimalEndpointLinks.REGISTERED_TWIN_DIRECT
#print axioms MasterPackage.MinimalEndpointLinks.MINIMAL_REGISTERED_LINK_PACKET_CLOSES

end MasterPackage.MinimalEndpointLinks
