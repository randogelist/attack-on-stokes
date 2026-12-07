import MasterPackage.SectorIdentityMinimal
import MasterPackage.GPTraceMomentRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiveFormulationsV4

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib

/-!
# Five formulations V4 over the minimal AX carrier

The GP/HVR coordinate identification and theoremic HVR/BKQR rib are retained
from V3.  Only the AHVR-facing side is retyped against
`AHVRSectorStatementMinimal`, removing the unused fields of the historical AX
bundle from this closure.
-/

/-- Common four-representation carrier for the minimal formulation. -/
def reducedRepresentationFamiliesV4
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) :
    RepresentationFamilies where
  gp := GPTraceMomentAt G
  hvr := HVRMomentAt M
  bkqr := BKQRAt (derivedBKQRData M)
  herglotz := HerglotzAt HERGLOTZ

/-- The two remaining logical ribs plus the exact GP/HVR coordinate match. -/
structure ReducedFiveFormulationEquivalenceInputV4
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) : Prop where
  WX_AHVR_IFF_GP :
    ∀ sector : MasterSector,
      AHVRSectorStatementMinimal U AX sector ↔
        GPTraceMomentAt G sector
  GP_HVR_IDENTIFICATION :
    GPTraceHausdorffIdentification G M
  WX_BKQR_IFF_HERGLOTZ :
    ∀ sector : MasterSector,
      BKQRAt (derivedBKQRData M) sector ↔
        HerglotzAt HERGLOTZ sector

/-- Assemble the pointwise minimal five-formulation atlas. -/
def ReducedFiveFormulationEquivalenceInputV4.toAtlas
    {U : UniversalCompletedLFamily}
    {AX : MinimalAXInputs}
    {G : GPTraceMomentData}
    {M : HausdorffMomentData}
    {HERGLOTZ : HerglotzData}
    (W : ReducedFiveFormulationEquivalenceInputV4 U AX G M HERGLOTZ) :
    MasterEquivalenceAtlasMinimal U AX
      (reducedRepresentationFamiliesV4 G M HERGLOTZ) where
  ahvr_iff_gp := W.WX_AHVR_IFF_GP
  gp_iff_hvr :=
    GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT
      G M W.GP_HVR_IDENTIFICATION
  hvr_iff_bkqr :=
    FiveFormulationsV2.HVR_MOMENT_AT_IFF_DERIVED_BKQR_AT M
  bkqr_iff_herglotz := W.WX_BKQR_IFF_HERGLOTZ

/-- Reduced five-formulation closure over any minimal AX input. -/
theorem REDUCED_FIVE_FORMULATION_CLOSURE_V4
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (WX_MASTER_COMPLETION :
      MasterCorrelationWorkInputMinimal U AX)
    (WX_EQUIVALENCE :
      ReducedFiveFormulationEquivalenceInputV4 U AX G M HERGLOTZ) :
    MASTER_PACKAGE_MINIMAL_AX
        U AX (reducedRepresentationFamiliesV4 G M HERGLOTZ) ∧
      CHALLENGERS U := by
  exact
    TWO_WX_MASTER_PACKAGE_MINIMAL_DEFEATS_CHALLENGERS
      U AX
      (reducedRepresentationFamiliesV4 G M HERGLOTZ)
      WX_MASTER_COMPLETION
      ⟨WX_EQUIVALENCE.toAtlas⟩

/-- Registered minimal closure; only the structural Cayley endpoint is fixed. -/
theorem REGISTERED_MINIMAL_AX_REDUCED_FIVE_FORMULATION_CLOSURE_V4
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (WX_MASTER_COMPLETION :
      MasterCorrelationWorkInputMinimal U REGISTERED_MINIMAL_AX_INPUTS)
    (WX_EQUIVALENCE :
      ReducedFiveFormulationEquivalenceInputV4
        U REGISTERED_MINIMAL_AX_INPUTS G M HERGLOTZ) :
    MASTER_PACKAGE_MINIMAL_AX
        U REGISTERED_MINIMAL_AX_INPUTS
        (reducedRepresentationFamiliesV4 G M HERGLOTZ) ∧
      CHALLENGERS U :=
  REDUCED_FIVE_FORMULATION_CLOSURE_V4
    U REGISTERED_MINIMAL_AX_INPUTS G M HERGLOTZ
    WX_MASTER_COMPLETION WX_EQUIVALENCE

#print axioms MasterPackage.FiveFormulationsV4.REDUCED_FIVE_FORMULATION_CLOSURE_V4
#print axioms MasterPackage.FiveFormulationsV4.REGISTERED_MINIMAL_AX_REDUCED_FIVE_FORMULATION_CLOSURE_V4

end MasterPackage.FiveFormulationsV4
