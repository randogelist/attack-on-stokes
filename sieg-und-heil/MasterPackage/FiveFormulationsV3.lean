import MasterPackage.FiveFormulationsV2
import MasterPackage.GPTraceMomentRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiveFormulationsV3

open LanglandsAssembly
open SectorIdentity
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib

/-!
# Five formulations V3 — two theoremic/identified middle ribs

V3 uses one GP trace-moment object and one HVR Hausdorff-moment object.

* GP <-> HVR follows from exact coordinate identification;
* HVR <-> BKQR is theoremic from the common Hausdorff moment tower.

Only two proposition-level representation ribs remain:

1. AHVR <-> GP;
2. BKQR <-> Herglotz.
-/

/-- Common five-formulation carrier for V3. -/
def reducedRepresentationFamiliesV3
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) :
    RepresentationFamilies where
  gp := GPTraceMomentAt G
  hvr := HVRMomentAt M
  bkqr := BKQRAt (derivedBKQRData M)
  herglotz := HerglotzAt HERGLOTZ

/--
Reduced representation packet.

The GP/HVR content is only the equality-of-coordinates identification.
HVR/BKQR requires no field.
-/
structure ReducedFiveFormulationEquivalenceInputV3
    (U : UniversalCompletedLFamily)
    (AX : AXInputs)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) : Prop where
  WX_AHVR_IFF_GP :
    ∀ sector : MasterSector,
      AHVRSectorStatement U AX sector ↔ GPTraceMomentAt G sector
  GP_HVR_IDENTIFICATION :
    GPTraceHausdorffIdentification G M
  WX_BKQR_IFF_HERGLOTZ :
    ∀ sector : MasterSector,
      BKQRAt (derivedBKQRData M) sector ↔
        HerglotzAt HERGLOTZ sector

def ReducedFiveFormulationEquivalenceInputV3.toAtlas
    {U : UniversalCompletedLFamily}
    {AX : AXInputs}
    {G : GPTraceMomentData}
    {M : HausdorffMomentData}
    {HERGLOTZ : HerglotzData}
    (W : ReducedFiveFormulationEquivalenceInputV3 U AX G M HERGLOTZ) :
    MasterEquivalenceAtlas U AX
      (reducedRepresentationFamiliesV3 G M HERGLOTZ) where
  ahvr_iff_gp := W.WX_AHVR_IFF_GP
  gp_iff_hvr :=
    GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT
      G M W.GP_HVR_IDENTIFICATION
  hvr_iff_bkqr :=
    FiveFormulationsV2.HVR_MOMENT_AT_IFF_DERIVED_BKQR_AT M
  bkqr_iff_herglotz := W.WX_BKQR_IFF_HERGLOTZ

/--
V3 closure: one master-completion input, one AHVR/GP rib, one coordinate
identification, and one BKQR/Herglotz rib.
-/
theorem REGISTERED_AX_REDUCED_FIVE_FORMULATION_CLOSURE_V3
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (WX_MASTER_COMPLETION :
      MasterCorrelationWorkInput U REGISTERED_AX_INPUTS)
    (WX_EQUIVALENCE :
      ReducedFiveFormulationEquivalenceInputV3
        U REGISTERED_AX_INPUTS G M HERGLOTZ) :
    MASTER_PACKAGE
        U REGISTERED_AX_INPUTS
        (reducedRepresentationFamiliesV3 G M HERGLOTZ) ∧
      CHALLENGERS U := by
  exact
    REGISTERED_AX_TWO_WX_MASTER_PACKAGE_DEFEATS_CHALLENGERS
      U
      (reducedRepresentationFamiliesV3 G M HERGLOTZ)
      WX_MASTER_COMPLETION
      ⟨WX_EQUIVALENCE.toAtlas⟩

#print axioms MasterPackage.FiveFormulationsV3.REGISTERED_AX_REDUCED_FIVE_FORMULATION_CLOSURE_V3

end MasterPackage.FiveFormulationsV3
