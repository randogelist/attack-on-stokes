import MasterPackage.FiveFormulations
import MasterPackage.MomentBKQRRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.FiveFormulationsV2

open LanglandsAssembly
open SectorIdentity
open FiveFormulations
open MomentBKQRRib

/-!
# Five formulations V2 — one theoremic representation rib

The HVR and BKQR formulations are both derived from one Hausdorff moment tower.
Therefore HVR <-> BKQR is no longer supplied as a WX input.

External ribs remaining:
1. AHVR <-> GP;
2. GP <-> HVR moment convergence;
3. derived BKQR <-> Herglotz.
-/

/-- Common representation carrier using one Hausdorff moment model. -/
def reducedRepresentationFamilies
    (GP : GPData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) :
    RepresentationFamilies where
  gp := GPAt GP
  hvr := HVRMomentAt M
  bkqr := BKQRAt (derivedBKQRData M)
  herglotz := HerglotzAt HERGLOTZ

/-- Pointwise theoremic HVR/BKQR equivalence. -/
theorem HVR_MOMENT_AT_IFF_DERIVED_BKQR_AT
    (M : HausdorffMomentData)
    (sector : MasterSector) :
    HVRMomentAt M sector ↔
      BKQRAt (derivedBKQRData M) sector := by
  constructor
  · intro h m
    constructor
    · exact h m
    · exact (h m).sub (h (m + 1))
  · intro h m
    exact (h m).1

/-- Only the three still-external representation ribs. -/
structure ReducedFiveFormulationEquivalenceInput
    (U : UniversalCompletedLFamily)
    (AX : AXInputs)
    (GP : GPData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) : Prop where
  WX_AHVR_IFF_GP :
    ∀ sector : MasterSector,
      AHVRSectorStatement U AX sector ↔ GPAt GP sector
  WX_GP_IFF_HVR_MOMENT :
    ∀ sector : MasterSector,
      GPAt GP sector ↔ HVRMomentAt M sector
  WX_BKQR_IFF_HERGLOTZ :
    ∀ sector : MasterSector,
      BKQRAt (derivedBKQRData M) sector ↔
        HerglotzAt HERGLOTZ sector

/-- The reduced three-WX packet assembles the full five-formulation atlas. -/
def ReducedFiveFormulationEquivalenceInput.toAtlas
    {U : UniversalCompletedLFamily}
    {AX : AXInputs}
    {GP : GPData}
    {M : HausdorffMomentData}
    {HERGLOTZ : HerglotzData}
    (W : ReducedFiveFormulationEquivalenceInput U AX GP M HERGLOTZ) :
    MasterEquivalenceAtlas U AX
      (reducedRepresentationFamilies GP M HERGLOTZ) where
  ahvr_iff_gp := W.WX_AHVR_IFF_GP
  gp_iff_hvr := W.WX_GP_IFF_HVR_MOMENT
  hvr_iff_bkqr := HVR_MOMENT_AT_IFF_DERIVED_BKQR_AT M
  bkqr_iff_herglotz := W.WX_BKQR_IFF_HERGLOTZ

/--
Reduced conditional closure: five master formulations and all Challengers with
one representation rib discharged theoremically.
-/
theorem REGISTERED_AX_REDUCED_FIVE_FORMULATION_CLOSURE
    (U : UniversalCompletedLFamily)
    (GP : GPData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (WX_MASTER_COMPLETION :
      MasterCorrelationWorkInput U REGISTERED_AX_INPUTS)
    (WX_EQUIVALENCE :
      ReducedFiveFormulationEquivalenceInput
        U REGISTERED_AX_INPUTS GP M HERGLOTZ) :
    MASTER_PACKAGE
        U REGISTERED_AX_INPUTS
        (reducedRepresentationFamilies GP M HERGLOTZ) ∧
      CHALLENGERS U := by
  exact
    REGISTERED_AX_TWO_WX_MASTER_PACKAGE_DEFEATS_CHALLENGERS
      U
      (reducedRepresentationFamilies GP M HERGLOTZ)
      WX_MASTER_COMPLETION
      ⟨WX_EQUIVALENCE.toAtlas⟩

#print axioms MasterPackage.FiveFormulationsV2.REGISTERED_AX_REDUCED_FIVE_FORMULATION_CLOSURE

end MasterPackage.FiveFormulationsV2
