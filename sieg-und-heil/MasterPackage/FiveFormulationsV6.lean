import MasterPackage.FiveFormulationsV5
import MasterPackage.CanonicalGPHVRRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiveFormulationsV6

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open CanonicalGPHVRRib

/-!
# Five formulations V6 — one canonical moment carrier

V6 derives the GP trace-moment object definitionally from the Hausdorff moment
tower.  Therefore no GP/HVR coordinate-identification input remains.

The explicit representation frontiers are now:

1. AHVR <-> canonical GP, sector by sector;
2. exact BKQR/Herglotz marked-coordinate sampling;
3. one-way BKQR -> Herglotz analytic reconstruction.
-/

/-- Four representation faces built from one Hausdorff tower and one profile. -/
def canonicalRepresentationFamiliesV6
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) :
    RepresentationFamilies where
  gp := GPTraceMomentAt (gpTraceDataOfHausdorff M)
  hvr := HVRMomentAt M
  bkqr := BKQRAt (derivedBKQRData M)
  herglotz := HerglotzAt HERGLOTZ

/-- Reduced V6 equivalence packet with no GP/HVR identification field. -/
structure ReducedFiveFormulationEquivalenceInputV6
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) : Prop where
  WX_AHVR_IFF_GP :
    ∀ sector : MasterSector,
      AHVRSectorStatementMinimal U AX sector ↔
        GPTraceMomentAt (gpTraceDataOfHausdorff M) sector
  BKQR_HERGLOTZ_SAMPLING :
    BKQRHerglotzSamplingIdentification
      (derivedBKQRData M) HERGLOTZ
  WX_BKQR_TO_HERGLOTZ :
    BKQRToHerglotzReconstruction
      (derivedBKQRData M) HERGLOTZ

/-- Assemble the complete minimal atlas from the V6 packet. -/
def ReducedFiveFormulationEquivalenceInputV6.toAtlas
    {U : UniversalCompletedLFamily}
    {AX : MinimalAXInputs}
    {M : HausdorffMomentData}
    {HERGLOTZ : HerglotzData}
    (W : ReducedFiveFormulationEquivalenceInputV6 U AX M HERGLOTZ) :
    MasterEquivalenceAtlasMinimal U AX
      (canonicalRepresentationFamiliesV6 M HERGLOTZ) where
  ahvr_iff_gp := W.WX_AHVR_IFF_GP
  gp_iff_hvr :=
    CANONICAL_GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT M
  hvr_iff_bkqr :=
    FiveFormulationsV2.HVR_MOMENT_AT_IFF_DERIVED_BKQR_AT M
  bkqr_iff_herglotz :=
    BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_RECONSTRUCTION
      (derivedBKQRData M)
      HERGLOTZ
      W.BKQR_HERGLOTZ_SAMPLING
      W.WX_BKQR_TO_HERGLOTZ

/-- Generic V6 closure over an arbitrary explicit minimal AX carrier. -/
theorem CANONICAL_MOMENT_FIVE_FORMULATION_CLOSURE_V6
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (WX_MASTER_COMPLETION :
      MasterCorrelationWorkInputMinimal U AX)
    (WX_EQUIVALENCE :
      ReducedFiveFormulationEquivalenceInputV6 U AX M HERGLOTZ) :
    MASTER_PACKAGE_MINIMAL_AX
        U AX (canonicalRepresentationFamiliesV6 M HERGLOTZ) ∧
      CHALLENGERS U := by
  exact
    TWO_WX_MASTER_PACKAGE_MINIMAL_DEFEATS_CHALLENGERS
      U AX
      (canonicalRepresentationFamiliesV6 M HERGLOTZ)
      WX_MASTER_COMPLETION
      ⟨WX_EQUIVALENCE.toAtlas⟩

#print axioms MasterPackage.FiveFormulationsV6.CANONICAL_MOMENT_FIVE_FORMULATION_CLOSURE_V6

end MasterPackage.FiveFormulationsV6
