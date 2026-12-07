import MasterPackage.FiveFormulationsV4
import MasterPackage.BKQRHerglotzSamplingRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiveFormulationsV5

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open FiveFormulationsV4
open BKQRHerglotzSamplingRib

/-!
# Five formulations V5 — sampled BKQR/Herglotz rib

V5 keeps the V4 minimal AX carrier and the two theoremic middle ribs:

* GP <-> HVR follows from exact coordinate identification;
* HVR <-> derived BKQR is theoremic.

The final BKQR/Herglotz equivalence is no longer one opaque `iff` input.
Instead it is assembled from:

1. exact sampling equalities identifying both BKQR towers with marked real
   coordinates of the Herglotz profile;
2. the single remaining analytic direction BKQR -> Herglotz.

Herglotz -> BKQR is then a theorem.
-/

/--
Reduced V5 representation packet.  The only logical representation providers
are AHVR ->/<- GP and the one-way BKQR -> Herglotz reconstruction.
-/
structure ReducedFiveFormulationEquivalenceInputV5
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
  BKQR_HERGLOTZ_SAMPLING :
    BKQRHerglotzSamplingIdentification
      (derivedBKQRData M) HERGLOTZ
  WX_BKQR_TO_HERGLOTZ :
    BKQRToHerglotzReconstruction
      (derivedBKQRData M) HERGLOTZ

/-- Assemble the complete pointwise atlas from the reduced V5 packet. -/
def ReducedFiveFormulationEquivalenceInputV5.toAtlas
    {U : UniversalCompletedLFamily}
    {AX : MinimalAXInputs}
    {G : GPTraceMomentData}
    {M : HausdorffMomentData}
    {HERGLOTZ : HerglotzData}
    (W : ReducedFiveFormulationEquivalenceInputV5 U AX G M HERGLOTZ) :
    MasterEquivalenceAtlasMinimal U AX
      (reducedRepresentationFamiliesV4 G M HERGLOTZ) where
  ahvr_iff_gp := W.WX_AHVR_IFF_GP
  gp_iff_hvr :=
    GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT
      G M W.GP_HVR_IDENTIFICATION
  hvr_iff_bkqr :=
    FiveFormulationsV2.HVR_MOMENT_AT_IFF_DERIVED_BKQR_AT M
  bkqr_iff_herglotz :=
    BKQR_AT_IFF_HERGLOTZ_AT_OF_SAMPLING_AND_RECONSTRUCTION
      (derivedBKQRData M)
      HERGLOTZ
      W.BKQR_HERGLOTZ_SAMPLING
      W.WX_BKQR_TO_HERGLOTZ

/-- Generic V5 closure over any explicit minimal AX carrier. -/
theorem REDUCED_FIVE_FORMULATION_CLOSURE_V5
    (U : UniversalCompletedLFamily)
    (AX : MinimalAXInputs)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (WX_MASTER_COMPLETION :
      MasterCorrelationWorkInputMinimal U AX)
    (WX_EQUIVALENCE :
      ReducedFiveFormulationEquivalenceInputV5 U AX G M HERGLOTZ) :
    MASTER_PACKAGE_MINIMAL_AX
        U AX (reducedRepresentationFamiliesV4 G M HERGLOTZ) ∧
      CHALLENGERS U := by
  exact
    TWO_WX_MASTER_PACKAGE_MINIMAL_DEFEATS_CHALLENGERS
      U AX
      (reducedRepresentationFamiliesV4 G M HERGLOTZ)
      WX_MASTER_COMPLETION
      ⟨WX_EQUIVALENCE.toAtlas⟩

/-- Registered minimal V5 closure; only the structural Cayley endpoint is fixed. -/
theorem REGISTERED_MINIMAL_AX_REDUCED_FIVE_FORMULATION_CLOSURE_V5
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (WX_MASTER_COMPLETION :
      MasterCorrelationWorkInputMinimal U REGISTERED_MINIMAL_AX_INPUTS)
    (WX_EQUIVALENCE :
      ReducedFiveFormulationEquivalenceInputV5
        U REGISTERED_MINIMAL_AX_INPUTS G M HERGLOTZ) :
    MASTER_PACKAGE_MINIMAL_AX
        U REGISTERED_MINIMAL_AX_INPUTS
        (reducedRepresentationFamiliesV4 G M HERGLOTZ) ∧
      CHALLENGERS U :=
  REDUCED_FIVE_FORMULATION_CLOSURE_V5
    U REGISTERED_MINIMAL_AX_INPUTS G M HERGLOTZ
    WX_MASTER_COMPLETION WX_EQUIVALENCE

#print axioms MasterPackage.FiveFormulationsV5.REDUCED_FIVE_FORMULATION_CLOSURE_V5
#print axioms MasterPackage.FiveFormulationsV5.REGISTERED_MINIMAL_AX_REDUCED_FIVE_FORMULATION_CLOSURE_V5

end MasterPackage.FiveFormulationsV5
