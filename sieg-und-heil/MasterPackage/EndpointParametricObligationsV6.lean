import MasterPackage.MasterObligationsV5

set_option autoImplicit false
noncomputable section

namespace MasterPackage.EndpointParametricObligationsV6

open LanglandsAssembly
open AttackOnTPC
open AttackOnTPC.ConjecturalClosure
open SectorIdentity
open SectorIdentityMinimal
open MinimalEndpointLinks
open MinimalEndpointLinksV2
open MasterObligationsV5

/-!
# Endpoint-parametric sector obligations V6

V5 reduced the historical ten-field AX carrier to the three registered endpoint
objects actually consumed by the closure.  V6 takes the next step: the
structural Cayley input, principal AHVRPNT anchor, and HVR Bernstein endpoint
are explicit parameters of the generic theorem.

Consequently, the generic closure theorem does not depend on any chosen
registered endpoint inhabitant.  A separate registered specialization below
instantiates exactly the three visible project inputs.
-/

/-- Six concrete sector obligations over arbitrary explicit endpoint objects. -/
structure EndpointParametricSectorObligationsV6
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ATierableAxiomEndpoints.PrincipalAHVRPNTEndpoint)
    (B : ATierableAxiomEndpoints.HVRBernsteinEndpoint)
    (A : ℕ → ℝ) : Prop where
  ZERO_LINE :
    AHVRSectorStatementMinimal U AX .zeroLine
  ONE_POINT_CHARACTERWISE_LIFT :
    OnePointLiftTo P
  AFFINE_CORRELATION :
    AHVRSectorStatementMinimal U AX .affineCorrelation
  AFFINE_TAIL :
    AHVRSectorStatementMinimal U AX .affineTail
  TWIN_BERNSTEIN_IDENTIFICATION :
    TwinBernsteinIdentificationTo A B
  TWIN_HVR_BERNSTEIN_EDGE :
    BernsteinRadiusOne B
  GOLDBACH_REFLECTION :
    AHVRSectorStatementMinimal U AX .goldbachReflection

/-- Convert the explicit endpoint packet to the six-sector normal form. -/
def EndpointParametricSectorObligationsV6.toSixSectorObligations
    {U : UniversalCompletedLFamily}
    {AX : MinimalAXInputs}
    {P : ATierableAxiomEndpoints.PrincipalAHVRPNTEndpoint}
    {B : ATierableAxiomEndpoints.HVRBernsteinEndpoint}
    {A : ℕ → ℝ}
    (h : EndpointParametricSectorObligationsV6 U AX P B A) :
    SixSectorObligationsMinimal U AX where
  ZERO_LINE := h.ZERO_LINE
  ONE_POINT :=
    ONE_POINT_MINIMAL_OF_CHARACTERWISE_LIFT_TO
      U AX P h.ONE_POINT_CHARACTERWISE_LIFT
  AFFINE_CORRELATION := h.AFFINE_CORRELATION
  AFFINE_TAIL := h.AFFINE_TAIL
  TWIN_PAIR :=
    TWIN_MINIMAL_OF_HVR_BERNSTEIN_TO
      U AX A B
      h.TWIN_BERNSTEIN_IDENTIFICATION
      h.TWIN_HVR_BERNSTEIN_EDGE
  GOLDBACH_REFLECTION := h.GOLDBACH_REFLECTION

/-- Arbitrary explicit endpoint objects close the minimal AHVR formulation. -/
theorem MASTER_AHVR_OF_ENDPOINT_PARAMETRIC_SECTORS_V6
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ATierableAxiomEndpoints.PrincipalAHVRPNTEndpoint)
    (B : ATierableAxiomEndpoints.HVRBernsteinEndpoint)
    (A : ℕ → ℝ)
    (h : EndpointParametricSectorObligationsV6 U AX P B A) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX :=
  h.toSixSectorObligations.toMaster

/-- Construct the first minimal WX packet without fixing registered endpoints. -/
def masterCorrelationWorkInputOfEndpointParametricSectorsV6
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ATierableAxiomEndpoints.PrincipalAHVRPNTEndpoint)
    (B : ATierableAxiomEndpoints.HVRBernsteinEndpoint)
    (A : ℕ → ℝ)
    (h : EndpointParametricSectorObligationsV6 U AX P B A) :
    MasterCorrelationWorkInputMinimal U AX where
  WX_AX_TO_MASTER_AHVR :=
    MASTER_AHVR_OF_ENDPOINT_PARAMETRIC_SECTORS_V6
      U AX P B A h

/-- Exact registered specialization of the endpoint-parametric obligation packet. -/
abbrev RegisteredEndpointParametricSectorObligationsV6
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ) : Prop :=
  EndpointParametricSectorObligationsV6
    U REGISTERED_MINIMAL_AX_INPUTS
    REGISTERED_PRINCIPAL_AHVRPNT_DIRECT
    REGISTERED_HVR_BERNSTEIN_DIRECT
    A

/-- Registered specialization; its dependency readout should contain exactly the three selected endpoint inputs. -/
theorem REGISTERED_MASTER_AHVR_OF_ENDPOINT_PARAMETRIC_SECTORS_V6
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (h : RegisteredEndpointParametricSectorObligationsV6 U A) :
    MASTER_FORMULATION_AHVR_MINIMAL U REGISTERED_MINIMAL_AX_INPUTS :=
  MASTER_AHVR_OF_ENDPOINT_PARAMETRIC_SECTORS_V6
    U REGISTERED_MINIMAL_AX_INPUTS
    REGISTERED_PRINCIPAL_AHVRPNT_DIRECT
    REGISTERED_HVR_BERNSTEIN_DIRECT
    A h

#print axioms MasterPackage.EndpointParametricObligationsV6.MASTER_AHVR_OF_ENDPOINT_PARAMETRIC_SECTORS_V6
#print axioms MasterPackage.EndpointParametricObligationsV6.REGISTERED_MASTER_AHVR_OF_ENDPOINT_PARAMETRIC_SECTORS_V6

end MasterPackage.EndpointParametricObligationsV6
