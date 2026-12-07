import MasterPackage.MasterObligations
import MasterPackage.AXOnePointLink
import MasterPackage.RegisteredTwinRibs

set_option autoImplicit false
noncomputable section

namespace MasterPackage.MasterObligationsV2

open LanglandsAssembly
open SectorIdentity
open MasterObligations
open AXOnePointLink
open RegisteredTwinRibs

/-!
# AX-linked master obligations V2

Two of the six sector obligations are now expressed through the registered
A-Tierable objects themselves:

* ONE_POINT is obtained from the exact statistic-identification link for
  AX_PRINCIPAL_AHVRPNT;
* TWIN_PAIR is obtained from the registered HVR Bernstein radius-one edge plus
  the exact twin moment-coordinate identification packet.

The remaining four sectors stay explicit.
-/

structure AXLinkedSectorObligations
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (I : TwinRegisteredEndpointIdentifications A) : Prop where
  ZERO_LINE :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .zeroLine
  ONE_POINT_AX_IDENTIFICATION :
    RegisteredOnePointIdentification
  AFFINE_CORRELATION :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .affineCorrelation
  AFFINE_TAIL :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .affineTail
  TWIN_HVR_BERNSTEIN_EDGE :
    REGISTERED_HVR_BERNSTEIN_EDGE
  GOLDBACH_REFLECTION :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .goldbachReflection

/-- AX-linked obligations reassemble the exact six-sector normal form. -/
def AXLinkedSectorObligations.toSixSectorObligations
    {U : UniversalCompletedLFamily}
    {A : ℕ → ℝ}
    {I : TwinRegisteredEndpointIdentifications A}
    (h : AXLinkedSectorObligations U A I) :
    SixSectorObligations U REGISTERED_AX_INPUTS where
  ZERO_LINE := h.ZERO_LINE
  ONE_POINT :=
    REGISTERED_ONE_POINT_OF_IDENTIFICATION U
      h.ONE_POINT_AX_IDENTIFICATION
  AFFINE_CORRELATION := h.AFFINE_CORRELATION
  AFFINE_TAIL := h.AFFINE_TAIL
  TWIN_PAIR :=
    (MASTER_TWIN_IFF_REGISTERED_HVR_BERNSTEIN U A I).mpr
      h.TWIN_HVR_BERNSTEIN_EDGE
  GOLDBACH_REFLECTION := h.GOLDBACH_REFLECTION

/-- AX-linked obligations imply the one registered AHVR master identity. -/
theorem MASTER_AHVR_OF_AX_LINKED_SECTOR_OBLIGATIONS
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (I : TwinRegisteredEndpointIdentifications A)
    (h : AXLinkedSectorObligations U A I) :
    MASTER_FORMULATION_AHVR U REGISTERED_AX_INPUTS :=
  h.toSixSectorObligations.toMaster

/-- Build the central master-completion packet from AX-linked obligations. -/
def masterCorrelationWorkInputOfAXLinkedSectors
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (I : TwinRegisteredEndpointIdentifications A)
    (h : AXLinkedSectorObligations U A I) :
    MasterCorrelationWorkInput U REGISTERED_AX_INPUTS where
  WX_AX_TO_MASTER_AHVR :=
    MASTER_AHVR_OF_AX_LINKED_SECTOR_OBLIGATIONS U A I h

#print axioms MasterPackage.MasterObligationsV2.MASTER_AHVR_OF_AX_LINKED_SECTOR_OBLIGATIONS

end MasterPackage.MasterObligationsV2
