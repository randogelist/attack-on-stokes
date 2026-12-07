import MasterPackage.FiveFormulationsV6
import MasterPackage.MasterObligationsV5
import MasterPackage.NativeCayleyMinimalAX

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV15

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open CanonicalGPHVRRib
open FiveFormulationsV6
open MasterObligationsV5
open NativeCayleyMinimalAX

/-!
# MASTER_PACKAGE canonical-moment public front door V15

V15 uses one Hausdorff moment tower as the common GP/HVR/BKQR coordinate
object.  The GP/HVR identification is therefore definitional and no longer an
input.

The remaining representation work is exactly:

* AHVR <-> canonical GP;
* exact marked-coordinate sampling of the Herglotz profile;
* one-way BKQR -> Herglotz reconstruction.
-/

/-- Public closure result over one common moment tower. -/
structure CanonicalMomentPublicClosureResultV15
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (AX : MinimalAXInputs) : Prop where
  masterPackage :
    MASTER_PACKAGE_MINIMAL_AX
      U AX (canonicalRepresentationFamiliesV6 M HERGLOTZ)
  challengers :
    CHALLENGERS U
  sectorNormalForm :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      Nonempty (SixSectorObligationsMinimal U AX)
  gpHvrDefinitional :
    GPTraceMomentFormulation (gpTraceDataOfHausdorff M) ↔
      HVRMomentFormulation M
  hvrBkqrTheoremic :
    HVRMomentFormulation M ↔
      BKQRFormulation (derivedBKQRData M)
  herglotzToBkqrBySampling :
    HerglotzFormulation HERGLOTZ →
      BKQRFormulation (derivedBKQRData M)
  bkqrHerglotzExact :
    BKQRFormulation (derivedBKQRData M) ↔
      HerglotzFormulation HERGLOTZ

/-- Generic V15 closure with no external GP/HVR identification argument. -/
theorem MASTER_PACKAGE_CANONICAL_MOMENT_PUBLIC_CONDITIONAL_CLOSURE_V15
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (AX : MinimalAXInputs)
    (SECTORS : SixSectorObligationsMinimal U AX)
    (WX_AHVR_IFF_GP :
      ∀ sector : MasterSector,
        AHVRSectorStatementMinimal U AX sector ↔
          GPTraceMomentAt (gpTraceDataOfHausdorff M) sector)
    (BKQR_HERGLOTZ_SAMPLING :
      BKQRHerglotzSamplingIdentification
        (derivedBKQRData M) HERGLOTZ)
    (WX_BKQR_TO_HERGLOTZ :
      BKQRToHerglotzReconstruction
        (derivedBKQRData M) HERGLOTZ) :
    CanonicalMomentPublicClosureResultV15
      U M HERGLOTZ AX := by
  let WX_MASTER : MasterCorrelationWorkInputMinimal U AX :=
    { WX_AX_TO_MASTER_AHVR := SECTORS.toMaster }
  let WX_EQUIVALENCE :
      ReducedFiveFormulationEquivalenceInputV6
        U AX M HERGLOTZ :=
    {
      WX_AHVR_IFF_GP := WX_AHVR_IFF_GP
      BKQR_HERGLOTZ_SAMPLING := BKQR_HERGLOTZ_SAMPLING
      WX_BKQR_TO_HERGLOTZ := WX_BKQR_TO_HERGLOTZ
    }
  have hmain :
      MASTER_PACKAGE_MINIMAL_AX
          U AX (canonicalRepresentationFamiliesV6 M HERGLOTZ) ∧
        CHALLENGERS U :=
    CANONICAL_MOMENT_FIVE_FORMULATION_CLOSURE_V6
      U AX M HERGLOTZ WX_MASTER WX_EQUIVALENCE
  exact
    ⟨hmain.1,
      hmain.2,
      MASTER_FORMULATION_AHVR_MINIMAL_IFF_SIX_SECTORS U AX,
      CANONICAL_GP_TRACE_MOMENT_IFF_HVR_MOMENT M,
      HVR_MOMENT_IFF_DERIVED_BKQR M,
      HERGLOTZ_FORMULATION_TO_BKQR_FORMULATION_OF_SAMPLING
        (derivedBKQRData M) HERGLOTZ BKQR_HERGLOTZ_SAMPLING,
      BKQR_FORMULATION_IFF_HERGLOTZ_FORMULATION_OF_SAMPLING_AND_RECONSTRUCTION
        (derivedBKQRData M)
        HERGLOTZ
        BKQR_HERGLOTZ_SAMPLING
        WX_BKQR_TO_HERGLOTZ⟩

/-- Native-Cayley V15 result type. -/
abbrev NativeCayleyCanonicalMomentPublicClosureResultV15
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) : Prop :=
  CanonicalMomentPublicClosureResultV15
    U M HERGLOTZ NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Current native-Cayley canonical-moment capstone. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_CANONICAL_MOMENT_PUBLIC_CONDITIONAL_CLOSURE_V15
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (SECTORS :
      SixSectorObligationsMinimal U NATIVE_CAYLEY_MINIMAL_AX_INPUTS)
    (WX_AHVR_IFF_GP :
      ∀ sector : MasterSector,
        AHVRSectorStatementMinimal
            U NATIVE_CAYLEY_MINIMAL_AX_INPUTS sector ↔
          GPTraceMomentAt (gpTraceDataOfHausdorff M) sector)
    (BKQR_HERGLOTZ_SAMPLING :
      BKQRHerglotzSamplingIdentification
        (derivedBKQRData M) HERGLOTZ)
    (WX_BKQR_TO_HERGLOTZ :
      BKQRToHerglotzReconstruction
        (derivedBKQRData M) HERGLOTZ) :
    NativeCayleyCanonicalMomentPublicClosureResultV15
      U M HERGLOTZ :=
  MASTER_PACKAGE_CANONICAL_MOMENT_PUBLIC_CONDITIONAL_CLOSURE_V15
    U M HERGLOTZ NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    SECTORS
    WX_AHVR_IFF_GP
    BKQR_HERGLOTZ_SAMPLING
    WX_BKQR_TO_HERGLOTZ

#print axioms MasterPackage.PublicFrontdoorV15.MASTER_PACKAGE_CANONICAL_MOMENT_PUBLIC_CONDITIONAL_CLOSURE_V15
#print axioms MasterPackage.PublicFrontdoorV15.NATIVE_CAYLEY_MASTER_PACKAGE_CANONICAL_MOMENT_PUBLIC_CONDITIONAL_CLOSURE_V15

end MasterPackage.PublicFrontdoorV15
