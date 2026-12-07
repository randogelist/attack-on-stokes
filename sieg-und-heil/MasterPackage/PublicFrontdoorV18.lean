import MasterPackage.PublicFrontdoorV17
import MasterPackage.ReciprocalTailBKQRHerglotzRib
import MasterPackage.GenuineHerglotzData

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV18

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open CanonicalGPHVRRib
open TailMajorantBKQRHerglotzRib
open ReciprocalTailBKQRHerglotzRib
open GenuineHerglotz
open MasterObligationsV5
open PublicFrontdoorV15
open PublicFrontdoorV17
open NativeCayleyMinimalAX

/-!
# MASTER_PACKAGE genuine reciprocal-tail public front door V18

V18 makes two previously implicit requirements explicit:

* the Herglotz profiles and their target are analytic on the upper half-plane
  and have nonnegative imaginary part there;
* the finite-coordinate approximation errors satisfy the concrete reciprocal
  rate `1 / (N + 1)`.

The reciprocal estimate theoremically supplies the abstract scalar-tail and
uniform-truncation objects used by V17 and V16.
-/

/-- The current public result with genuine Herglotz semantics. -/
structure GenuineReciprocalTailPublicClosureResultV18
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs) : Prop where
  closure :
    CanonicalMomentPublicClosureResultV15
      U M D.toHerglotzData AX
  profileGenuine :
    ∀ sector r,
      AnalyticOnNhd ℂ (D.profile sector r) upperHalfPlane ∧
        ∀ z, z ∈ upperHalfPlane →
          0 ≤ (D.profile sector r z).im
  targetGenuine :
    ∀ sector,
      AnalyticOnNhd ℂ (D.targetProfile sector) upperHalfPlane ∧
        ∀ z, z ∈ upperHalfPlane →
          0 ≤ (D.targetProfile sector z).im

/-- Generic genuine-Herglotz closure with the explicit reciprocal tail rate. -/
theorem MASTER_PACKAGE_GENUINE_HERGLOTZ_RECIPROCAL_TAIL_PUBLIC_CONDITIONAL_CLOSURE_V18
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (SECTORS : SixSectorObligationsMinimal U AX)
    (WX_AHVR_IFF_GP :
      ∀ sector : MasterSector,
        AHVRSectorStatementMinimal U AX sector ↔
          GPTraceMomentAt (gpTraceDataOfHausdorff M) sector)
    (BKQR_HERGLOTZ_SAMPLING :
      BKQRHerglotzSamplingIdentification
        (derivedBKQRData M) D.toHerglotzData)
    (BKQR_HERGLOTZ_RECIPROCAL_TAIL :
      BKQRHerglotzReciprocalTailRepresentation
        (derivedBKQRData M) D.toHerglotzData) :
    GenuineReciprocalTailPublicClosureResultV18
      U M D AX := by
  have hclosure :
      CanonicalMomentPublicClosureResultV15
        U M D.toHerglotzData AX :=
    MASTER_PACKAGE_TAIL_MAJORANT_PUBLIC_CONDITIONAL_CLOSURE_V17
      U M D.toHerglotzData AX
      SECTORS
      WX_AHVR_IFF_GP
      BKQR_HERGLOTZ_SAMPLING
      BKQR_HERGLOTZ_RECIPROCAL_TAIL.toTailMajorantRepresentation
  exact
    ⟨hclosure,
      fun sector r =>
        ⟨D.profile_analytic sector r,
          D.profile_im_nonneg sector r⟩,
      fun sector =>
        ⟨D.target_analytic sector,
          D.target_im_nonneg sector⟩⟩

/-- Native-Cayley V18 result type. -/
abbrev NativeCayleyGenuineReciprocalTailPublicClosureResultV18
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData) : Prop :=
  GenuineReciprocalTailPublicClosureResultV18
    U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Current native-Cayley genuine-Herglotz reciprocal-tail capstone. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_GENUINE_HERGLOTZ_RECIPROCAL_TAIL_PUBLIC_CONDITIONAL_CLOSURE_V18
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (SECTORS :
      SixSectorObligationsMinimal U NATIVE_CAYLEY_MINIMAL_AX_INPUTS)
    (WX_AHVR_IFF_GP :
      ∀ sector : MasterSector,
        AHVRSectorStatementMinimal
            U NATIVE_CAYLEY_MINIMAL_AX_INPUTS sector ↔
          GPTraceMomentAt (gpTraceDataOfHausdorff M) sector)
    (BKQR_HERGLOTZ_SAMPLING :
      BKQRHerglotzSamplingIdentification
        (derivedBKQRData M) D.toHerglotzData)
    (BKQR_HERGLOTZ_RECIPROCAL_TAIL :
      BKQRHerglotzReciprocalTailRepresentation
        (derivedBKQRData M) D.toHerglotzData) :
    NativeCayleyGenuineReciprocalTailPublicClosureResultV18
      U M D :=
  MASTER_PACKAGE_GENUINE_HERGLOTZ_RECIPROCAL_TAIL_PUBLIC_CONDITIONAL_CLOSURE_V18
    U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    SECTORS
    WX_AHVR_IFF_GP
    BKQR_HERGLOTZ_SAMPLING
    BKQR_HERGLOTZ_RECIPROCAL_TAIL

#print axioms MasterPackage.PublicFrontdoorV18.MASTER_PACKAGE_GENUINE_HERGLOTZ_RECIPROCAL_TAIL_PUBLIC_CONDITIONAL_CLOSURE_V18
#print axioms MasterPackage.PublicFrontdoorV18.NATIVE_CAYLEY_MASTER_PACKAGE_GENUINE_HERGLOTZ_RECIPROCAL_TAIL_PUBLIC_CONDITIONAL_CLOSURE_V18

end MasterPackage.PublicFrontdoorV18
