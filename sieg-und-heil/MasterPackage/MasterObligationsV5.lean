import MasterPackage.MinimalEndpointLinksV2

set_option autoImplicit false
noncomputable section

namespace MasterPackage.MasterObligationsV5

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open MinimalEndpointLinks
open MinimalEndpointLinksV2

/-!
# Minimal registered master obligations V5

V5 assembles the six AHVR sectors over `MinimalAXInputs`.  Its registered
boundary contains only:

* the structural Cayley endpoint used by the zero-line sector;
* the principal AHVRPNT endpoint used to anchor the character-wise one-point
  family;
* the HVR Bernstein endpoint used by the exact twin coordinate link.

The other fields of the historical ten-field AX batch are absent from this
closure type.
-/

/-- Six named obligations comprising the minimal AHVR identity. -/
structure SixSectorObligationsMinimal
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) : Prop where
  ZERO_LINE :
    AHVRSectorStatementMinimal U AX .zeroLine
  ONE_POINT :
    AHVRSectorStatementMinimal U AX .onePoint
  AFFINE_CORRELATION :
    AHVRSectorStatementMinimal U AX .affineCorrelation
  AFFINE_TAIL :
    AHVRSectorStatementMinimal U AX .affineTail
  TWIN_PAIR :
    AHVRSectorStatementMinimal U AX .twinPair
  GOLDBACH_REFLECTION :
    AHVRSectorStatementMinimal U AX .goldbachReflection

/-- Project the minimal master identity to its six named obligations. -/
def SixSectorObligationsMinimal.ofMaster
    {U : UniversalCompletedLFamily}
    {AX : MinimalAXInputs}
    (h : MASTER_FORMULATION_AHVR_MINIMAL U AX) :
    SixSectorObligationsMinimal U AX where
  ZERO_LINE := h .zeroLine
  ONE_POINT := h .onePoint
  AFFINE_CORRELATION := h .affineCorrelation
  AFFINE_TAIL := h .affineTail
  TWIN_PAIR := h .twinPair
  GOLDBACH_REFLECTION := h .goldbachReflection

/-- Reassemble the minimal master identity from the six named obligations. -/
def SixSectorObligationsMinimal.toMaster
    {U : UniversalCompletedLFamily}
    {AX : MinimalAXInputs}
    (h : SixSectorObligationsMinimal U AX) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX := by
  intro sector
  cases sector with
  | zeroLine => exact h.ZERO_LINE
  | onePoint => exact h.ONE_POINT
  | affineCorrelation => exact h.AFFINE_CORRELATION
  | affineTail => exact h.AFFINE_TAIL
  | twinPair => exact h.TWIN_PAIR
  | goldbachReflection => exact h.GOLDBACH_REFLECTION

/-- Exact six-sector normal form of the minimal master identity. -/
theorem MASTER_FORMULATION_AHVR_MINIMAL_IFF_SIX_SECTORS
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      Nonempty (SixSectorObligationsMinimal U AX) := by
  constructor
  · intro h
    exact ⟨SixSectorObligationsMinimal.ofMaster h⟩
  · rintro ⟨h⟩
    exact h.toMaster

/-- Honest registered obligations over the minimal carrier. -/
structure MinimalAXLinkedSectorObligationsV5
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ) : Prop where
  ZERO_LINE :
    AHVRSectorStatementMinimal U REGISTERED_MINIMAL_AX_INPUTS .zeroLine
  ONE_POINT_CHARACTERWISE_LIFT :
    RegisteredOnePointLiftDirect
  AFFINE_CORRELATION :
    AHVRSectorStatementMinimal U REGISTERED_MINIMAL_AX_INPUTS .affineCorrelation
  AFFINE_TAIL :
    AHVRSectorStatementMinimal U REGISTERED_MINIMAL_AX_INPUTS .affineTail
  TWIN_BERNSTEIN_IDENTIFICATION :
    RegisteredTwinBernsteinIdentificationDirect A
  TWIN_HVR_BERNSTEIN_EDGE :
    REGISTERED_HVR_BERNSTEIN_EDGE_DIRECT
  GOLDBACH_REFLECTION :
    AHVRSectorStatementMinimal U REGISTERED_MINIMAL_AX_INPUTS .goldbachReflection

/-- Convert the linked V5 obligations to the six-sector normal form. -/
def MinimalAXLinkedSectorObligationsV5.toSixSectorObligations
    {U : UniversalCompletedLFamily}
    {A : ℕ → ℝ}
    (h : MinimalAXLinkedSectorObligationsV5 U A) :
    SixSectorObligationsMinimal U REGISTERED_MINIMAL_AX_INPUTS where
  ZERO_LINE := h.ZERO_LINE
  ONE_POINT :=
    REGISTERED_ONE_POINT_MINIMAL_DIRECT
      U REGISTERED_MINIMAL_AX_INPUTS h.ONE_POINT_CHARACTERWISE_LIFT
  AFFINE_CORRELATION := h.AFFINE_CORRELATION
  AFFINE_TAIL := h.AFFINE_TAIL
  TWIN_PAIR :=
    REGISTERED_TWIN_MINIMAL_DIRECT
      U REGISTERED_MINIMAL_AX_INPUTS A
      h.TWIN_BERNSTEIN_IDENTIFICATION
      h.TWIN_HVR_BERNSTEIN_EDGE
  GOLDBACH_REFLECTION := h.GOLDBACH_REFLECTION

/-- The V5 obligations close the minimal registered AHVR formulation. -/
theorem MASTER_AHVR_OF_MINIMAL_AX_LINKED_SECTORS_V5
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (h : MinimalAXLinkedSectorObligationsV5 U A) :
    MASTER_FORMULATION_AHVR_MINIMAL U REGISTERED_MINIMAL_AX_INPUTS :=
  h.toSixSectorObligations.toMaster

/-- Construct the first minimal WX packet from the explicit V5 obligations. -/
def masterCorrelationWorkInputOfMinimalAXLinkedSectorsV5
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (h : MinimalAXLinkedSectorObligationsV5 U A) :
    MasterCorrelationWorkInputMinimal U REGISTERED_MINIMAL_AX_INPUTS where
  WX_AX_TO_MASTER_AHVR :=
    MASTER_AHVR_OF_MINIMAL_AX_LINKED_SECTORS_V5 U A h

#print axioms MasterPackage.MasterObligationsV5.MASTER_FORMULATION_AHVR_MINIMAL_IFF_SIX_SECTORS
#print axioms MasterPackage.MasterObligationsV5.MASTER_AHVR_OF_MINIMAL_AX_LINKED_SECTORS_V5

end MasterPackage.MasterObligationsV5
