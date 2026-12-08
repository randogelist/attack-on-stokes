import MasterPackage.GoldbachSectorGPRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AHVRCanonicalGPBridgeV22

open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open MomentBKQRRib
open CanonicalGPHVRRib
open GoldbachSectorGPRib

/-!
# Four-sector AHVR/canonical-GP bridge packet

The V21 public front door accepted one pointwise equivalence over all six
sectors.  The twin and Goldbach coordinates are now theoremic after replacing
those two coordinates of the common Hausdorff tower by their literal arithmetic
traces.

Only the other four sector bridges remain explicit inputs here.
-/

/-- The four AHVR/GP equivalences not yet supplied by arithmetic trace theorems. -/
structure FourSectorAHVRCanonicalGPBridges
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData) : Prop where
  ZERO_LINE :
    AHVRSectorStatementMinimal U AX .zeroLine ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithTwinAndGoldbach M))
        .zeroLine
  ONE_POINT :
    AHVRSectorStatementMinimal U AX .onePoint ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithTwinAndGoldbach M))
        .onePoint
  AFFINE_CORRELATION :
    AHVRSectorStatementMinimal U AX .affineCorrelation ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithTwinAndGoldbach M))
        .affineCorrelation
  AFFINE_TAIL :
    AHVRSectorStatementMinimal U AX .affineTail ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithTwinAndGoldbach M))
        .affineTail

/-- Assemble the full pointwise atlas, proving twin and Goldbach internally. -/
theorem FourSectorAHVRCanonicalGPBridges.toPointwise
    {U : LanglandsAssembly.UniversalCompletedLFamily}
    {AX : MinimalAXInputs}
    {M : HausdorffMomentData}
    (B : FourSectorAHVRCanonicalGPBridges U AX M) :
    ∀ sector : MasterSector,
      AHVRSectorStatementMinimal U AX sector ↔
        GPTraceMomentAt
          (gpTraceDataOfHausdorff (hausdorffWithTwinAndGoldbach M))
          sector := by
  intro sector
  cases sector with
  | zeroLine => exact B.ZERO_LINE
  | onePoint => exact B.ONE_POINT
  | affineCorrelation => exact B.AFFINE_CORRELATION
  | affineTail => exact B.AFFINE_TAIL
  | twinPair =>
      exact AHVR_TWIN_IFF_COMBINED_CANONICAL_GP U AX M
  | goldbachReflection =>
      exact AHVR_GOLDBACH_IFF_COMBINED_CANONICAL_GP U AX M

/-- The two arithmetic sectors no longer occur as fields of the bridge packet. -/
theorem TWIN_AND_GOLDBACH_ARE_THEOREMIC
    (U : LanglandsAssembly.UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData) :
    (AHVRSectorStatementMinimal U AX .twinPair ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithTwinAndGoldbach M))
        .twinPair) ∧
    (AHVRSectorStatementMinimal U AX .goldbachReflection ↔
      GPTraceMomentAt
        (gpTraceDataOfHausdorff (hausdorffWithTwinAndGoldbach M))
        .goldbachReflection) :=
  ⟨AHVR_TWIN_IFF_COMBINED_CANONICAL_GP U AX M,
    AHVR_GOLDBACH_IFF_COMBINED_CANONICAL_GP U AX M⟩

#print axioms MasterPackage.AHVRCanonicalGPBridgeV22.FourSectorAHVRCanonicalGPBridges.toPointwise
#print axioms MasterPackage.AHVRCanonicalGPBridgeV22.TWIN_AND_GOLDBACH_ARE_THEOREMIC

end MasterPackage.AHVRCanonicalGPBridgeV22
