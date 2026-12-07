import MasterPackage.PublicFrontdoorV16
import MasterPackage.TailMajorantBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV17

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open CanonicalGPHVRRib
open TruncatedBKQRHerglotzRib
open TailMajorantBKQRHerglotzRib
open MasterObligationsV5
open PublicFrontdoorV15
open PublicFrontdoorV16
open NativeCayleyMinimalAX

/-!
# MASTER_PACKAGE scalar-tail public front door V17

V17 derives the V16 uniform-truncation object from one scalar error sequence
that bounds both profile and target truncation errors and tends to zero.
-/

/-- Generic V17 closure from a scalar tail majorant. -/
theorem MASTER_PACKAGE_TAIL_MAJORANT_PUBLIC_CONDITIONAL_CLOSURE_V17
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
    (BKQR_HERGLOTZ_TAIL :
      BKQRHerglotzTailMajorantRepresentation
        (derivedBKQRData M) HERGLOTZ) :
    CanonicalMomentPublicClosureResultV15
      U M HERGLOTZ AX :=
  MASTER_PACKAGE_TRUNCATION_PUBLIC_CONDITIONAL_CLOSURE_V16
    U M HERGLOTZ AX
    SECTORS
    WX_AHVR_IFF_GP
    BKQR_HERGLOTZ_SAMPLING
    BKQR_HERGLOTZ_TAIL.toTruncationRepresentation

/-- Current native-Cayley V17 closure. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_TAIL_MAJORANT_PUBLIC_CONDITIONAL_CLOSURE_V17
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
    (BKQR_HERGLOTZ_TAIL :
      BKQRHerglotzTailMajorantRepresentation
        (derivedBKQRData M) HERGLOTZ) :
    NativeCayleyCanonicalMomentPublicClosureResultV15
      U M HERGLOTZ :=
  MASTER_PACKAGE_TAIL_MAJORANT_PUBLIC_CONDITIONAL_CLOSURE_V17
    U M HERGLOTZ NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    SECTORS
    WX_AHVR_IFF_GP
    BKQR_HERGLOTZ_SAMPLING
    BKQR_HERGLOTZ_TAIL

#print axioms MasterPackage.PublicFrontdoorV17.MASTER_PACKAGE_TAIL_MAJORANT_PUBLIC_CONDITIONAL_CLOSURE_V17
#print axioms MasterPackage.PublicFrontdoorV17.NATIVE_CAYLEY_MASTER_PACKAGE_TAIL_MAJORANT_PUBLIC_CONDITIONAL_CLOSURE_V17

end MasterPackage.PublicFrontdoorV17
