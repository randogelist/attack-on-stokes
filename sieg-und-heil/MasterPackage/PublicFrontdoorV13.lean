import MasterPackage.FiveFormulationsV5
import MasterPackage.MasterObligationsV5

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV13

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open FiveFormulationsV4
open FiveFormulationsV5
open BKQRHerglotzSamplingRib
open MasterObligationsV5

/-!
# MASTER_PACKAGE sampled-Herglotz public front door V13

V13 keeps the exact six-sector core of V12 and reduces the last representation
`iff` input.  The BKQR/Herglotz edge is supplied by:

* exact marked-coordinate equalities for both BKQR towers;
* one one-way analytic reconstruction theorem BKQR -> Herglotz.

The reverse implication Herglotz -> BKQR is proved by profile evaluation and
continuity of the real-part map.
-/

/-- Public closure result with the final representation edge exposed in split form. -/
structure SampledHerglotzPublicClosureResultV13
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (AX : MinimalAXInputs) : Prop where
  masterPackage :
    MASTER_PACKAGE_MINIMAL_AX
      U AX (reducedRepresentationFamiliesV4 G M HERGLOTZ)
  challengers :
    CHALLENGERS U
  sectorNormalForm :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      Nonempty (SixSectorObligationsMinimal U AX)
  gpHvrTheoremic :
    GPTraceMomentFormulation G ↔ HVRMomentFormulation M
  hvrBkqrTheoremic :
    HVRMomentFormulation M ↔
      BKQRFormulation (derivedBKQRData M)
  herglotzToBkqrBySampling :
    HerglotzFormulation HERGLOTZ →
      BKQRFormulation (derivedBKQRData M)
  bkqrHerglotzExact :
    BKQRFormulation (derivedBKQRData M) ↔
      HerglotzFormulation HERGLOTZ

/--
Core V13 closure from six sectors, exact GP/HVR coordinates, exact BKQR profile
sampling, and the sole remaining one-way analytic reconstruction provider.
-/
theorem MASTER_PACKAGE_SAMPLED_HERGLOTZ_PUBLIC_CONDITIONAL_CLOSURE_V13
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (AX : MinimalAXInputs)
    (SECTORS : SixSectorObligationsMinimal U AX)
    (WX_AHVR_IFF_GP :
      ∀ sector : MasterSector,
        AHVRSectorStatementMinimal U AX sector ↔
          GPTraceMomentAt G sector)
    (GP_HVR_IDENTIFICATION :
      GPTraceHausdorffIdentification G M)
    (BKQR_HERGLOTZ_SAMPLING :
      BKQRHerglotzSamplingIdentification
        (derivedBKQRData M) HERGLOTZ)
    (WX_BKQR_TO_HERGLOTZ :
      BKQRToHerglotzReconstruction
        (derivedBKQRData M) HERGLOTZ) :
    SampledHerglotzPublicClosureResultV13
      U G M HERGLOTZ AX := by
  let WX_MASTER : MasterCorrelationWorkInputMinimal U AX :=
    { WX_AX_TO_MASTER_AHVR := SECTORS.toMaster }
  let WX_EQUIVALENCE :
      ReducedFiveFormulationEquivalenceInputV5
        U AX G M HERGLOTZ :=
    {
      WX_AHVR_IFF_GP := WX_AHVR_IFF_GP
      GP_HVR_IDENTIFICATION := GP_HVR_IDENTIFICATION
      BKQR_HERGLOTZ_SAMPLING := BKQR_HERGLOTZ_SAMPLING
      WX_BKQR_TO_HERGLOTZ := WX_BKQR_TO_HERGLOTZ
    }
  have hmain :
      MASTER_PACKAGE_MINIMAL_AX
          U AX (reducedRepresentationFamiliesV4 G M HERGLOTZ) ∧
        CHALLENGERS U :=
    REDUCED_FIVE_FORMULATION_CLOSURE_V5
      U AX G M HERGLOTZ WX_MASTER WX_EQUIVALENCE
  exact
    ⟨hmain.1,
      hmain.2,
      MASTER_FORMULATION_AHVR_MINIMAL_IFF_SIX_SECTORS U AX,
      GP_TRACE_MOMENT_IFF_HVR_MOMENT
        G M GP_HVR_IDENTIFICATION,
      HVR_MOMENT_IFF_DERIVED_BKQR M,
      HERGLOTZ_FORMULATION_TO_BKQR_FORMULATION_OF_SAMPLING
        (derivedBKQRData M) HERGLOTZ BKQR_HERGLOTZ_SAMPLING,
      BKQR_FORMULATION_IFF_HERGLOTZ_FORMULATION_OF_SAMPLING_AND_RECONSTRUCTION
        (derivedBKQRData M)
        HERGLOTZ
        BKQR_HERGLOTZ_SAMPLING
        WX_BKQR_TO_HERGLOTZ⟩

/-- Registered result type fixing only the structural Cayley endpoint. -/
abbrev RegisteredSampledHerglotzPublicClosureResultV13
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) : Prop :=
  SampledHerglotzPublicClosureResultV13
    U G M HERGLOTZ REGISTERED_MINIMAL_AX_INPUTS

/-- Registered V13 specialization; all other content remains explicit. -/
theorem REGISTERED_MASTER_PACKAGE_SAMPLED_HERGLOTZ_PUBLIC_CONDITIONAL_CLOSURE_V13
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (SECTORS :
      SixSectorObligationsMinimal U REGISTERED_MINIMAL_AX_INPUTS)
    (WX_AHVR_IFF_GP :
      ∀ sector : MasterSector,
        AHVRSectorStatementMinimal
            U REGISTERED_MINIMAL_AX_INPUTS sector ↔
          GPTraceMomentAt G sector)
    (GP_HVR_IDENTIFICATION :
      GPTraceHausdorffIdentification G M)
    (BKQR_HERGLOTZ_SAMPLING :
      BKQRHerglotzSamplingIdentification
        (derivedBKQRData M) HERGLOTZ)
    (WX_BKQR_TO_HERGLOTZ :
      BKQRToHerglotzReconstruction
        (derivedBKQRData M) HERGLOTZ) :
    RegisteredSampledHerglotzPublicClosureResultV13
      U G M HERGLOTZ :=
  MASTER_PACKAGE_SAMPLED_HERGLOTZ_PUBLIC_CONDITIONAL_CLOSURE_V13
    U G M HERGLOTZ REGISTERED_MINIMAL_AX_INPUTS
    SECTORS
    WX_AHVR_IFF_GP
    GP_HVR_IDENTIFICATION
    BKQR_HERGLOTZ_SAMPLING
    WX_BKQR_TO_HERGLOTZ

#print axioms MasterPackage.PublicFrontdoorV13.MASTER_PACKAGE_SAMPLED_HERGLOTZ_PUBLIC_CONDITIONAL_CLOSURE_V13
#print axioms MasterPackage.PublicFrontdoorV13.REGISTERED_MASTER_PACKAGE_SAMPLED_HERGLOTZ_PUBLIC_CONDITIONAL_CLOSURE_V13

end MasterPackage.PublicFrontdoorV13
