import MasterPackage.CanonicalAllSectorGPMasterV28

set_option autoImplicit false
noncomputable section

namespace MasterPackage.ReducedCanonicalGPMasterV29

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open GPTraceMomentRib
open CanonicalGPHVRRib
open MomentBKQRRib
open OnePointSectorGPRib
open AHVRCanonicalGPBridgeV26
open GPMasterInputV27
open CanonicalAllSectorGPMasterV28
open MasterObligationsV5

/-!
# Reduced canonical GP master V29

The explicit one-point provider already proves the literal prime-to-zero
reconstruction limit for every presented primitive-character/test task.
Consequently the one-point coordinate of the canonical GP formulation is not a
remaining conjectural input.

V29 removes that automatically satisfied coordinate.  The reduced root carries
exactly the other five sector limits: zero-line, affine correlation, affine
tail, twin, and Goldbach.
-/

/-- The five GP sector limits not discharged by the one-point provider alone. -/
def MASTER_FORMULATION_GP_REDUCED
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) : Prop :=
  GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P))
      .zeroLine ∧
  GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P))
      .affineCorrelation ∧
  GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P))
      .affineTail ∧
  GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P))
      .twinPair ∧
  GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P))
      .goldbachReflection

/-- The full canonical GP law restricts to the five non-one-point coordinates. -/
theorem REDUCED_GP_OF_CANONICAL_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (h : MASTER_FORMULATION_GP_CANONICAL U AX P) :
    MASTER_FORMULATION_GP_REDUCED U AX P :=
  ⟨h .zeroLine,
    h .affineCorrelation,
    h .affineTail,
    h .twinPair,
    h .goldbachReflection⟩

/-- The explicit one-point provider restores the omitted GP coordinate. -/
theorem CANONICAL_GP_OF_REDUCED_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (h : MASTER_FORMULATION_GP_REDUCED U AX P) :
    MASTER_FORMULATION_GP_CANONICAL U AX P := by
  change ∀ sector : MasterSector,
    GPTraceMomentAt
      (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P))
      sector
  intro sector
  cases sector with
  | zeroLine =>
      exact h.1
  | onePoint =>
      have hOnePoint :
          AHVRSectorStatementMinimal U AX .onePoint :=
        ⟨P.ONE_POINT_REALIZATION.endpoint⟩
      have hCanonical :=
        (AHVR_ONE_POINT_IFF_ALL_SECTOR_CANONICAL_GP
          U AX
          P.ZERO_LINE_PRESENTATION
          P.ONE_POINT_REALIZATION
          zeroBackgroundHausdorffData).mp hOnePoint
      simpa [
        canonicalAllSectorHausdorffData,
        allSectorHausdorffData
      ] using hCanonical
  | affineCorrelation =>
      exact h.2.1
  | affineTail =>
      exact h.2.2.1
  | twinPair =>
      exact h.2.2.2.1
  | goldbachReflection =>
      exact h.2.2.2.2

/-- The canonical six-sector GP formulation is exactly its reduced five-sector root. -/
theorem CANONICAL_GP_IFF_REDUCED_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) :
    MASTER_FORMULATION_GP_CANONICAL U AX P ↔
      MASTER_FORMULATION_GP_REDUCED U AX P :=
  ⟨REDUCED_GP_OF_CANONICAL_GP U AX P,
    CANONICAL_GP_OF_REDUCED_GP U AX P⟩

/-- The AHVR master law is exactly the reduced five-sector GP root. -/
theorem MASTER_AHVR_IFF_REDUCED_GP
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      MASTER_FORMULATION_GP_REDUCED U AX P :=
  (MASTER_AHVR_IFF_CANONICAL_GP U AX P).trans
    (CANONICAL_GP_IFF_REDUCED_GP U AX P)

/-- The reduced GP root remains equivalent to the exact six named sectors. -/
theorem REDUCED_GP_IFF_SIX_SECTORS
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) :
    MASTER_FORMULATION_GP_REDUCED U AX P ↔
      Nonempty (SixSectorObligationsMinimal U AX) :=
  (CANONICAL_GP_IFF_REDUCED_GP U AX P).symm.trans
    (CANONICAL_GP_IFF_SIX_SECTORS U AX P)

#print axioms MasterPackage.ReducedCanonicalGPMasterV29.CANONICAL_GP_OF_REDUCED_GP
#print axioms MasterPackage.ReducedCanonicalGPMasterV29.CANONICAL_GP_IFF_REDUCED_GP
#print axioms MasterPackage.ReducedCanonicalGPMasterV29.MASTER_AHVR_IFF_REDUCED_GP
#print axioms MasterPackage.ReducedCanonicalGPMasterV29.REDUCED_GP_IFF_SIX_SECTORS

end MasterPackage.ReducedCanonicalGPMasterV29
