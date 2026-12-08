import MasterPackage.PublicFrontdoorV30
import MasterPackage.ReducedCanonicalGPMasterV31

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV31

open LanglandsAssembly
open SectorIdentityMinimal
open MomentBKQRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open ReducedCanonicalGPMasterV30
open AffinePrimePowerStrippingV31
open ReducedCanonicalGPMasterV31
open PublicFrontdoorV21
open PublicFrontdoorV30
open NativeCayleyMinimalAX

/-!
# MASTER_PACKAGE three-coordinate GP public front door V31

V31 replaces the independent affine-tail GP premise by an explicit
prime-power-stripping provider applied to the affine-correlation GP law.  The
remaining common-GP root contains zero-line, affine-correlation, and Goldbach.

This is a conditional reduction.  The stripping provider is not asserted to
have an unconditional inhabitant.
-/

/-- Generic V31 closure from three GP coordinates and explicit stripping. -/
theorem MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V31
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (PROVIDERS : ExplicitAHVRGPProviders U)
    (STRIPPING : AffinePrimePowerStrippingProvider)
    (GP_MASTER_THREE :
      MASTER_FORMULATION_GP_THREE_SECTOR U AX PROVIDERS)
    (BKQR_HERGLOTZ_INTERPOLATING_SERIES :
      BKQRHerglotzInterpolatingSeriesExpansion
        (derivedBKQRData
          (canonicalAllSectorHausdorffData U AX PROVIDERS))
        D.toHerglotzData) :
    GenuineInterpolatingSeriesPublicClosureResultV21
      U
      (canonicalAllSectorHausdorffData U AX PROVIDERS)
      D
      AX
      BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_FOUR_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V30
    U D AX
    PROVIDERS
    (FOUR_SECTOR_GP_OF_THREE_SECTOR_GP
      U AX PROVIDERS STRIPPING GP_MASTER_THREE)
    BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- Native-Cayley V31 result type. -/
abbrev NativeCayleyThreeSectorGPPublicClosureResultV31
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (P : ExplicitAHVRGPProviders U)
    (S : BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData
        (canonicalAllSectorHausdorffData
          U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P))
      D.toHerglotzData) : Prop :=
  NativeCayleyFourSectorGPPublicClosureResultV30
    U D P S

/-- Current native-Cayley three-coordinate conditional capstone. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V31
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (PROVIDERS : ExplicitAHVRGPProviders U)
    (STRIPPING : AffinePrimePowerStrippingProvider)
    (GP_MASTER_THREE :
      MASTER_FORMULATION_GP_THREE_SECTOR
        U NATIVE_CAYLEY_MINIMAL_AX_INPUTS PROVIDERS)
    (BKQR_HERGLOTZ_INTERPOLATING_SERIES :
      BKQRHerglotzInterpolatingSeriesExpansion
        (derivedBKQRData
          (canonicalAllSectorHausdorffData
            U NATIVE_CAYLEY_MINIMAL_AX_INPUTS PROVIDERS))
        D.toHerglotzData) :
    NativeCayleyThreeSectorGPPublicClosureResultV31
      U D PROVIDERS BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V31
    U D NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    PROVIDERS
    STRIPPING
    GP_MASTER_THREE
    BKQR_HERGLOTZ_INTERPOLATING_SERIES

#print axioms MasterPackage.PublicFrontdoorV31.MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V31
#print axioms MasterPackage.PublicFrontdoorV31.NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V31

end MasterPackage.PublicFrontdoorV31
