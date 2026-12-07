import MasterPackage.MasterObligations
import MasterPackage.AXOnePointLink
import MasterPackage.AXTwinLink

set_option autoImplicit false
noncomputable section

namespace MasterPackage.MasterObligationsV3

open LanglandsAssembly
open SectorIdentity
open MasterObligations
open AXOnePointLink
open AXTwinLink
open RegisteredTwinRibs

/-!
# Minimal AX-linked master obligations V3

The one-point and twin sectors are both tied to the exact registered AX objects,
but the twin route now consumes only the coordinates required for closure.

Direct sector obligations:
* ZERO_LINE
* AFFINE_CORRELATION
* AFFINE_TAIL
* GOLDBACH_REFLECTION

AX-linked obligations:
* ONE_POINT: principal AHVRPNT literal-statistic identification
* TWIN_PAIR: exact ratio readout + Bernstein coordinate identification +
  registered Bernstein radius-one edge
-/

structure MinimalAXLinkedSectorObligations
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ) : Prop where
  ZERO_LINE :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .zeroLine
  ONE_POINT_AX_IDENTIFICATION :
    RegisteredOnePointIdentification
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

def MinimalAXLinkedSectorObligations.toSixSectorObligations
    {U : UniversalCompletedLFamily}
    {A : ℕ → ℝ}
    (h : MinimalAXLinkedSectorObligations U A) :
    SixSectorObligations U REGISTERED_AX_INPUTS where
  ZERO_LINE := h.ZERO_LINE
  ONE_POINT :=
    REGISTERED_ONE_POINT_OF_IDENTIFICATION U
      h.ONE_POINT_AX_IDENTIFICATION
  AFFINE_CORRELATION := h.AFFINE_CORRELATION
  AFFINE_TAIL := h.AFFINE_TAIL
  TWIN_PAIR :=
    MASTER_TWIN_OF_REGISTERED_HVR_BERNSTEIN
      U A h.TWIN_BERNSTEIN_IDENTIFICATION
      h.TWIN_HVR_BERNSTEIN_EDGE
  GOLDBACH_REFLECTION := h.GOLDBACH_REFLECTION

theorem MASTER_AHVR_OF_MINIMAL_AX_LINKED_SECTORS
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (h : MinimalAXLinkedSectorObligations U A) :
    MASTER_FORMULATION_AHVR U REGISTERED_AX_INPUTS :=
  h.toSixSectorObligations.toMaster

def masterCorrelationWorkInputOfMinimalAXLinkedSectors
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (h : MinimalAXLinkedSectorObligations U A) :
    MasterCorrelationWorkInput U REGISTERED_AX_INPUTS where
  WX_AX_TO_MASTER_AHVR :=
    MASTER_AHVR_OF_MINIMAL_AX_LINKED_SECTORS U A h

#print axioms MasterPackage.MasterObligationsV3.MASTER_AHVR_OF_MINIMAL_AX_LINKED_SECTORS

end MasterPackage.MasterObligationsV3
