import MasterPackage.SectorIdentity

set_option autoImplicit false
noncomputable section

namespace MasterPackage.MasterObligations

open LanglandsAssembly
open SectorIdentity

/-!
# Exact decomposition of the one AHVR master identity

The public master statement remains one universal sector-indexed identity.
For development and cyclic admission, it is exactly equivalent to six named
sector obligations.

This is a logical decomposition only; it proves none of the six obligations.
-/

/-- Six named closure obligations comprising the one master identity. -/
structure SixSectorObligations
    (U : UniversalCompletedLFamily)
    (AX : AXInputs) : Prop where
  ZERO_LINE :
    AHVRSectorStatement U AX .zeroLine
  ONE_POINT :
    AHVRSectorStatement U AX .onePoint
  AFFINE_CORRELATION :
    AHVRSectorStatement U AX .affineCorrelation
  AFFINE_TAIL :
    AHVRSectorStatement U AX .affineTail
  TWIN_PAIR :
    AHVRSectorStatement U AX .twinPair
  GOLDBACH_REFLECTION :
    AHVRSectorStatement U AX .goldbachReflection

/-- The universal sector-indexed identity produces all six named obligations. -/
def SixSectorObligations.ofMaster
    {U : UniversalCompletedLFamily}
    {AX : AXInputs}
    (h : MASTER_FORMULATION_AHVR U AX) :
    SixSectorObligations U AX where
  ZERO_LINE := h .zeroLine
  ONE_POINT := h .onePoint
  AFFINE_CORRELATION := h .affineCorrelation
  AFFINE_TAIL := h .affineTail
  TWIN_PAIR := h .twinPair
  GOLDBACH_REFLECTION := h .goldbachReflection

/-- The six named obligations reassemble the one universal master identity. -/
def SixSectorObligations.toMaster
    {U : UniversalCompletedLFamily}
    {AX : AXInputs}
    (h : SixSectorObligations U AX) :
    MASTER_FORMULATION_AHVR U AX := by
  intro sector
  cases sector with
  | zeroLine => exact h.ZERO_LINE
  | onePoint => exact h.ONE_POINT
  | affineCorrelation => exact h.AFFINE_CORRELATION
  | affineTail => exact h.AFFINE_TAIL
  | twinPair => exact h.TWIN_PAIR
  | goldbachReflection => exact h.GOLDBACH_REFLECTION

/-- Exact six-sector normal form of the one master identity. -/
theorem MASTER_FORMULATION_AHVR_IFF_SIX_SECTOR_OBLIGATIONS
    (U : UniversalCompletedLFamily)
    (AX : AXInputs) :
    MASTER_FORMULATION_AHVR U AX ↔
      Nonempty (SixSectorObligations U AX) := by
  constructor
  · intro h
    exact ⟨SixSectorObligations.ofMaster h⟩
  · rintro ⟨h⟩
    exact h.toMaster

/-- Registered-AX version used by the theorem-development queue. -/
abbrev RegisteredSixSectorObligations
    (U : UniversalCompletedLFamily) : Prop :=
  Nonempty (SixSectorObligations U REGISTERED_AX_INPUTS)

/-- Registered six-sector obligations are exactly the registered AHVR master identity. -/
theorem REGISTERED_MASTER_IFF_SIX_SECTOR_OBLIGATIONS
    (U : UniversalCompletedLFamily) :
    MASTER_FORMULATION_AHVR U REGISTERED_AX_INPUTS ↔
      RegisteredSixSectorObligations U :=
  MASTER_FORMULATION_AHVR_IFF_SIX_SECTOR_OBLIGATIONS
    U REGISTERED_AX_INPUTS

/-- Build the central master-completion WX packet from the six explicit sectors. -/
def masterCorrelationWorkInputOfSixSectors
    (U : UniversalCompletedLFamily)
    (h : RegisteredSixSectorObligations U) :
    MasterCorrelationWorkInput U REGISTERED_AX_INPUTS where
  WX_AX_TO_MASTER_AHVR :=
    (REGISTERED_MASTER_IFF_SIX_SECTOR_OBLIGATIONS U).mpr h

#print axioms MasterPackage.MasterObligations.REGISTERED_MASTER_IFF_SIX_SECTOR_OBLIGATIONS

end MasterPackage.MasterObligations
