import MasterPackage.FrontierV23
import MasterPackage.AffineSingularSeriesPositivityV33

set_option autoImplicit false
noncomputable section

namespace MasterPackage.NativeStrippingFrontdoorV33

open LanglandsAssembly
open SectorIdentityMinimal
open MomentBKQRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open AffinePrimePowerStrippingV31
open AffineSingularSeriesPositivityV33
open ReducedCanonicalGPMasterV31
open PublicFrontdoorV21
open PublicFrontdoorV31
open FrontierV23
open NativeCayleyMinimalAX

/-!
# V33: three-coordinate master frontier without an independent stripping field

The two elementary modules V32 and V33 supply the previous stripping
provider from actual Mangoldt mass and a positive singular-series bound.
The V31 result type and remaining AHVR/GP and BKQR/Herglotz inputs are
unchanged. This is a source-level conditional reduction, not a proof of
the remaining conjectural coordinates or native-checked certification.
-/

/-- V31's separate arithmetic provider is no longer an argument. -/
theorem MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V33
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (PROVIDERS : ExplicitAHVRGPProviders U)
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
  MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V31
    U D AX PROVIDERS NATIVE_AFFINE_PRIME_POWER_STRIPPING
    GP_MASTER_THREE BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- The native-Cayley specialization with exactly three remaining input groups. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V33
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (PROVIDERS : ExplicitAHVRGPProviders U)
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
  NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V31
    U D PROVIDERS NATIVE_AFFINE_PRIME_POWER_STRIPPING
    GP_MASTER_THREE BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- The reduced frontier: no PRIME_POWER_STRIPPING field. -/
structure MASTER_FRONTIER_NATIVE_STRIPPING_V33
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs) where
  AHVR_GP_PROVIDERS :
    ExplicitAHVRGPProviders U
  GP_MASTER_THREE :
    MASTER_FORMULATION_GP_THREE_SECTOR
      U AX AHVR_GP_PROVIDERS
  BKQR_HERGLOTZ_INTERPOLATING_SERIES :
    BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData
        (canonicalAllSectorHausdorffData U AX AHVR_GP_PROVIDERS))
      D.toHerglotzData

/-- Backwards compatibility: construct the old frontier from the new one. -/
def MASTER_FRONTIER_NATIVE_STRIPPING_V33.toV23
    {U : UniversalCompletedLFamily}
    {D : GenuineHerglotzData}
    {AX : MinimalAXInputs}
    (F : MASTER_FRONTIER_NATIVE_STRIPPING_V33 U D AX) :
    MASTER_FRONTIER_V23 U D AX where
  AHVR_GP_PROVIDERS := F.AHVR_GP_PROVIDERS
  PRIME_POWER_STRIPPING := NATIVE_AFFINE_PRIME_POWER_STRIPPING
  GP_MASTER_THREE := F.GP_MASTER_THREE
  BKQR_HERGLOTZ_INTERPOLATING_SERIES := F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

theorem MASTER_FRONTIER_NATIVE_STRIPPING_V33_CLOSES
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_NATIVE_STRIPPING_V33 U D AX) :
    GenuineInterpolatingSeriesPublicClosureResultV21
      U
      (canonicalAllSectorHausdorffData U AX F.AHVR_GP_PROVIDERS)
      D AX F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V33
    U D AX F.AHVR_GP_PROVIDERS F.GP_MASTER_THREE
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

abbrev NATIVE_CAYLEY_MASTER_FRONTIER_NATIVE_STRIPPING_V33
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData) :=
  MASTER_FRONTIER_NATIVE_STRIPPING_V33 U D NATIVE_CAYLEY_MINIMAL_AX_INPUTS

theorem NATIVE_CAYLEY_MASTER_FRONTIER_NATIVE_STRIPPING_V33_CLOSES
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_NATIVE_STRIPPING_V33 U D) :
    NativeCayleyThreeSectorGPPublicClosureResultV31
      U D F.AHVR_GP_PROVIDERS F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V33
    U D F.AHVR_GP_PROVIDERS F.GP_MASTER_THREE
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

end MasterPackage.NativeStrippingFrontdoorV33

#print axioms MasterPackage.NativeStrippingFrontdoorV33.MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V33
#print axioms MasterPackage.NativeStrippingFrontdoorV33.NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V33
#print axioms MasterPackage.NativeStrippingFrontdoorV33.MASTER_FRONTIER_NATIVE_STRIPPING_V33_CLOSES
#print axioms MasterPackage.NativeStrippingFrontdoorV33.NATIVE_CAYLEY_MASTER_FRONTIER_NATIVE_STRIPPING_V33_CLOSES
