import MasterPackage.MasterObligations
import MasterPackage.AXOnePointLinkV2
import MasterPackage.AXTwinLink

set_option autoImplicit false
noncomputable section

namespace MasterPackage.MasterObligationsV4

open LanglandsAssembly
open SectorIdentity
open MasterObligations
open AXOnePointLinkV2
open AXTwinLink
open RegisteredTwinRibs

/-!
# Minimal honest AX-linked master obligations V4

Direct sectors:
* ZERO_LINE
* AFFINE_CORRELATION
* AFFINE_TAIL
* GOLDBACH_REFLECTION

Registered-object links:
* ONE_POINT uses an actual character-wise AHVRPNT lift, anchored only at the
  registered modulus-one principal endpoint;
* TWIN_PAIR uses the minimal registered HVR-Bernstein route.

This supersedes the V3 one-point packet.
-/

structure MinimalAXLinkedSectorObligationsV4
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ) : Prop where
  ZERO_LINE :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .zeroLine
  ONE_POINT_CHARACTERWISE_LIFT :
    RegisteredOnePointLift
  AFFINE_CORRELATION :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .affineCorrelation
  AFFINE_TAIL :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .affineTail
  TWIN_BERNSTEIN_IDENTIFICATION :
    RegisteredTwinBernsteinIdentification A
  TWIN_HVR_BERNSTEIN_EDGE :
    REGISTERED_HVR_BERNSTEIN_EDGE
  GOLDBACH_REFLECTION :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .goldbachReflection

def MinimalAXLinkedSectorObligationsV4.toSixSectorObligations
    {U : UniversalCompletedLFamily}
    {A : ℕ → ℝ}
    (h : MinimalAXLinkedSectorObligationsV4 U A) :
    SixSectorObligations U REGISTERED_AX_INPUTS where
  ZERO_LINE := h.ZERO_LINE
  ONE_POINT :=
    REGISTERED_ONE_POINT_OF_CHARACTERWISE_LIFT
      U h.ONE_POINT_CHARACTERWISE_LIFT
  AFFINE_CORRELATION := h.AFFINE_CORRELATION
  AFFINE_TAIL := h.AFFINE_TAIL
  TWIN_PAIR :=
    MASTER_TWIN_OF_REGISTERED_HVR_BERNSTEIN
      U A h.TWIN_BERNSTEIN_IDENTIFICATION
      h.TWIN_HVR_BERNSTEIN_EDGE
  GOLDBACH_REFLECTION := h.GOLDBACH_REFLECTION

theorem MASTER_AHVR_OF_MINIMAL_AX_LINKED_SECTORS_V4
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (h : MinimalAXLinkedSectorObligationsV4 U A) :
    MASTER_FORMULATION_AHVR U REGISTERED_AX_INPUTS :=
  h.toSixSectorObligations.toMaster

def masterCorrelationWorkInputOfMinimalAXLinkedSectorsV4
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (h : MinimalAXLinkedSectorObligationsV4 U A) :
    MasterCorrelationWorkInput U REGISTERED_AX_INPUTS where
  WX_AX_TO_MASTER_AHVR :=
    MASTER_AHVR_OF_MINIMAL_AX_LINKED_SECTORS_V4 U A h

#print axioms MasterPackage.MasterObligationsV4.MASTER_AHVR_OF_MINIMAL_AX_LINKED_SECTORS_V4

end MasterPackage.MasterObligationsV4
