import MasterPackage.MinimalEndpointLinks
import MasterPackage.SectorIdentityMinimal

set_option autoImplicit false
noncomputable section

namespace MasterPackage.MinimalEndpointLinksV2

open LanglandsAssembly
open AttackOnTPC
open AttackOnTPC.ConjecturalClosure
open SectorIdentity
open SectorIdentityMinimal
open MinimalEndpointLinks

/-!
# Minimal endpoint links over the minimal sector carrier

This adapter reuses the endpoint-parametric coordinate packets from
`MinimalEndpointLinks` while targeting `AHVRSectorStatementMinimal`.
No complete registered AX bundle appears in these theorem types.
-/

/-- A character-wise lift closes the minimal one-point sector. -/
theorem ONE_POINT_MINIMAL_OF_CHARACTERWISE_LIFT_TO
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ATierableAxiomEndpoints.PrincipalAHVRPNTEndpoint)
    (h : OnePointLiftTo P) :
    AHVRSectorStatementMinimal U AX .onePoint := by
  rcases h with ⟨L⟩
  change AHVRPNTATierToSharp.SharpLiftConditions
  exact ⟨L.family⟩

/-- The minimal twin sector is exactly the Bernstein edge at the supplied endpoint. -/
theorem TWIN_MINIMAL_IFF_HVR_BERNSTEIN_TO
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (A : ℕ → ℝ)
    (B : ATierableAxiomEndpoints.HVRBernsteinEndpoint)
    (I : TwinBernsteinIdentificationTo A B) :
    AHVRSectorStatementMinimal U AX .twinPair ↔
      BernsteinRadiusOne B := by
  change AttackOnTPC.GPTailFloor ↔ BernsteinRadiusOne B
  exact
    AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.symm.trans
      (TPC_IFF_BERNSTEIN_RADIUS_ONE
        A I.exactRatioReadout B I.bernstein)

/-- The supplied Bernstein edge closes the minimal twin sector. -/
theorem TWIN_MINIMAL_OF_HVR_BERNSTEIN_TO
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (A : ℕ → ℝ)
    (B : ATierableAxiomEndpoints.HVRBernsteinEndpoint)
    (I : TwinBernsteinIdentificationTo A B)
    (h : BernsteinRadiusOne B) :
    AHVRSectorStatementMinimal U AX .twinPair :=
  (TWIN_MINIMAL_IFF_HVR_BERNSTEIN_TO U AX A B I).mpr h

/-- Direct registered one-point wrapper over the minimal carrier. -/
theorem REGISTERED_ONE_POINT_MINIMAL_DIRECT
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (h : RegisteredOnePointLiftDirect) :
    AHVRSectorStatementMinimal U AX .onePoint :=
  ONE_POINT_MINIMAL_OF_CHARACTERWISE_LIFT_TO
    U AX REGISTERED_PRINCIPAL_AHVRPNT_DIRECT h

/-- Direct registered twin wrapper over the minimal carrier. -/
theorem REGISTERED_TWIN_MINIMAL_DIRECT
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (A : ℕ → ℝ)
    (I : RegisteredTwinBernsteinIdentificationDirect A)
    (h : REGISTERED_HVR_BERNSTEIN_EDGE_DIRECT) :
    AHVRSectorStatementMinimal U AX .twinPair :=
  TWIN_MINIMAL_OF_HVR_BERNSTEIN_TO
    U AX A REGISTERED_HVR_BERNSTEIN_DIRECT I h

/-- The two direct registered links close exactly the two linked minimal sectors. -/
theorem MINIMAL_REGISTERED_LINK_PACKET_CLOSES_MINIMAL
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (A : ℕ → ℝ)
    (P : MinimalRegisteredLinkPacket A) :
    AHVRSectorStatementMinimal U AX .onePoint ∧
      AHVRSectorStatementMinimal U AX .twinPair := by
  exact
    ⟨REGISTERED_ONE_POINT_MINIMAL_DIRECT U AX P.onePointLift,
      REGISTERED_TWIN_MINIMAL_DIRECT
        U AX A P.twinIdentification P.twinEdge⟩

#print axioms MasterPackage.MinimalEndpointLinksV2.ONE_POINT_MINIMAL_OF_CHARACTERWISE_LIFT_TO
#print axioms MasterPackage.MinimalEndpointLinksV2.TWIN_MINIMAL_IFF_HVR_BERNSTEIN_TO
#print axioms MasterPackage.MinimalEndpointLinksV2.REGISTERED_ONE_POINT_MINIMAL_DIRECT
#print axioms MasterPackage.MinimalEndpointLinksV2.REGISTERED_TWIN_MINIMAL_DIRECT
#print axioms MasterPackage.MinimalEndpointLinksV2.MINIMAL_REGISTERED_LINK_PACKET_CLOSES_MINIMAL

end MasterPackage.MinimalEndpointLinksV2
