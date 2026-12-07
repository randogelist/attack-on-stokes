import MasterPackage.PublicFrontdoorV15
import MasterPackage.TruncatedBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV16

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open CanonicalGPHVRRib
open TruncatedBKQRHerglotzRib
open MasterObligationsV5
open PublicFrontdoorV15
open NativeCayleyMinimalAX

/-!
# MASTER_PACKAGE truncation public front door V16

V16 replaces the opaque one-way `BKQR -> Herglotz` reconstruction field by an
explicit finite-truncation representation with uniform profile tails and
convergent target truncations.

The full representation frontier is therefore:

* AHVR <-> canonical GP;
* exact marked-coordinate sampling;
* finite BKQR coordinate representations of every truncation;
* uniform cutoff-tail control and target-truncation convergence.
-/

/-- Generic V16 closure through controlled finite truncations. -/
theorem MASTER_PACKAGE_TRUNCATION_PUBLIC_CONDITIONAL_CLOSURE_V16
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
    (BKQR_HERGLOTZ_TRUNCATION :
      BKQRHerglotzTruncationRepresentation
        (derivedBKQRData M) HERGLOTZ) :
    CanonicalMomentPublicClosureResultV15
      U M HERGLOTZ AX :=
  MASTER_PACKAGE_CANONICAL_MOMENT_PUBLIC_CONDITIONAL_CLOSURE_V15
    U M HERGLOTZ AX
    SECTORS
    WX_AHVR_IFF_GP
    BKQR_HERGLOTZ_SAMPLING
    (truncationRepresentationReconstruction
      (derivedBKQRData M)
      HERGLOTZ
      BKQR_HERGLOTZ_TRUNCATION)

/-- Current native-Cayley V16 closure. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_TRUNCATION_PUBLIC_CONDITIONAL_CLOSURE_V16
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
    (BKQR_HERGLOTZ_TRUNCATION :
      BKQRHerglotzTruncationRepresentation
        (derivedBKQRData M) HERGLOTZ) :
    NativeCayleyCanonicalMomentPublicClosureResultV15
      U M HERGLOTZ :=
  MASTER_PACKAGE_TRUNCATION_PUBLIC_CONDITIONAL_CLOSURE_V16
    U M HERGLOTZ NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    SECTORS
    WX_AHVR_IFF_GP
    BKQR_HERGLOTZ_SAMPLING
    BKQR_HERGLOTZ_TRUNCATION

#print axioms MasterPackage.PublicFrontdoorV16.MASTER_PACKAGE_TRUNCATION_PUBLIC_CONDITIONAL_CLOSURE_V16
#print axioms MasterPackage.PublicFrontdoorV16.NATIVE_CAYLEY_MASTER_PACKAGE_TRUNCATION_PUBLIC_CONDITIONAL_CLOSURE_V16

end MasterPackage.PublicFrontdoorV16
