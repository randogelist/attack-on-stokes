import MasterPackage.PublicFrontdoorV15
import MasterPackage.FiniteBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteProfileClosure

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open FiniteBKQRHerglotzRib
open CanonicalGPHVRRib
open MasterObligationsV5
open NativeCayleyMinimalAX
open PublicFrontdoorV15

/-!
# Finite-profile conditional closure

This route is a strict specialization of V15.  When the Herglotz profile is an
exact finite linear combination of the two BKQR moment towers at every profile
point, finite-sum continuity proves BKQR -> Herglotz.  The analytic
reconstruction structure is then constructed theoremically.

No claim is made that the intended full infinite Herglotz transform has finite
coordinate support.
-/

/-- Generic finite-profile closure over an arbitrary minimal AX carrier. -/
theorem MASTER_PACKAGE_FINITE_PROFILE_PUBLIC_CONDITIONAL_CLOSURE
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
    (FINITE_PROFILE :
      FiniteBKQRHerglotzRepresentation
        (derivedBKQRData M) HERGLOTZ) :
    CanonicalMomentPublicClosureResultV15
      U M HERGLOTZ AX :=
  MASTER_PACKAGE_CANONICAL_MOMENT_PUBLIC_CONDITIONAL_CLOSURE_V15
    U M HERGLOTZ AX
    SECTORS
    WX_AHVR_IFF_GP
    BKQR_HERGLOTZ_SAMPLING
    (finiteRepresentationReconstruction
      (derivedBKQRData M) HERGLOTZ FINITE_PROFILE)

/-- Native-Cayley finite-profile closure. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_FINITE_PROFILE_PUBLIC_CONDITIONAL_CLOSURE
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
    (FINITE_PROFILE :
      FiniteBKQRHerglotzRepresentation
        (derivedBKQRData M) HERGLOTZ) :
    NativeCayleyCanonicalMomentPublicClosureResultV15
      U M HERGLOTZ :=
  NATIVE_CAYLEY_MASTER_PACKAGE_CANONICAL_MOMENT_PUBLIC_CONDITIONAL_CLOSURE_V15
    U M HERGLOTZ
    SECTORS
    WX_AHVR_IFF_GP
    BKQR_HERGLOTZ_SAMPLING
    (finiteRepresentationReconstruction
      (derivedBKQRData M) HERGLOTZ FINITE_PROFILE)

#print axioms MasterPackage.FiniteProfileClosure.MASTER_PACKAGE_FINITE_PROFILE_PUBLIC_CONDITIONAL_CLOSURE
#print axioms MasterPackage.FiniteProfileClosure.NATIVE_CAYLEY_MASTER_PACKAGE_FINITE_PROFILE_PUBLIC_CONDITIONAL_CLOSURE

end MasterPackage.FiniteProfileClosure
