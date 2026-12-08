import MasterPackage.AffineSingularSeriesConvergenceStage2V34_uncompiled
import MasterPackage.PublicFrontdoorV31

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineNativeProviderStage3V34

open LanglandsAssembly
open SectorIdentityMinimal
open MomentBKQRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open AHVRCanonicalGPBridgeV26
open ZeroLineSectorGPRib
open OnePointSectorGPRib
open CanonicalAllSectorGPMasterV28
open ReducedCanonicalGPMasterV31
open PublicFrontdoorV21
open PublicFrontdoorV31
open NativeCayleyMinimalAX
open AffineSingularSeriesConvergenceStage2V34

/-!
# V34 provider and front-door stage — UNCOMPILED

After the staged arithmetic proves genuine convergence of every eligible affine
singular series, the old affine-series provider is reconstructed theoremically.
The remaining provider data are exactly:

* a complete zero-line presentation;
* the explicit one-point realization.

This file then reuses the already native-work-passed V31 result type and master
closure.  It remains source-only until an exact remote native audit is recorded.
-/

/-- Actual data remaining in the canonical provider packet. -/
structure NativeAHVRGPProvidersV34 (U : UniversalCompletedLFamily) where
  ZERO_LINE_PRESENTATION : ZeroLineTaskPresentation U
  ONE_POINT_REALIZATION : OnePointGPRealization

/-- Reconstruct the exact V26 provider packet without a new carrier. -/
def NativeAHVRGPProvidersV34.toExplicit
    {U : UniversalCompletedLFamily}
    (P : NativeAHVRGPProvidersV34 U) :
    ExplicitAHVRGPProviders U where
  ZERO_LINE_PRESENTATION := P.ZERO_LINE_PRESENTATION
  ONE_POINT_REALIZATION := P.ONE_POINT_REALIZATION
  AFFINE_SINGULAR_SERIES := NATIVE_AFFINE_SINGULAR_SERIES_SECTOR

/-- Native-Cayley closure with only the two actual provider-data fields. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V34
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (P : NativeAHVRGPProvidersV34 U)
    (GP_MASTER_THREE :
      MASTER_FORMULATION_GP_THREE_SECTOR
        U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.toExplicit)
    (BKQR_HERGLOTZ_INTERPOLATING_SERIES :
      BKQRHerglotzInterpolatingSeriesExpansion
        (derivedBKQRData
          (canonicalAllSectorHausdorffData
            U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P.toExplicit))
        D.toHerglotzData) :
    NativeCayleyThreeSectorGPPublicClosureResultV31
      U D P.toExplicit BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V31
    U D P.toExplicit
    NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE
    GP_MASTER_THREE
    BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- Staged V34 frontier: two provider-data fields, three GP limits, one series. -/
structure NATIVE_MASTER_FRONTIER_STAGE3_V34
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData) where
  PROVIDERS : NativeAHVRGPProvidersV34 U
  GP_MASTER_THREE :
    MASTER_FORMULATION_GP_THREE_SECTOR
      U NATIVE_CAYLEY_MINIMAL_AX_INPUTS PROVIDERS.toExplicit
  BKQR_HERGLOTZ_INTERPOLATING_SERIES :
    BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData
        (canonicalAllSectorHausdorffData
          U NATIVE_CAYLEY_MINIMAL_AX_INPUTS PROVIDERS.toExplicit))
      D.toHerglotzData

/-- The staged V34 frontier closes the V31 result type. -/
theorem NATIVE_MASTER_FRONTIER_STAGE3_V34_CLOSES
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (F : NATIVE_MASTER_FRONTIER_STAGE3_V34 U D) :
    NativeCayleyThreeSectorGPPublicClosureResultV31
      U D F.PROVIDERS.toExplicit
      F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V34
    U D F.PROVIDERS F.GP_MASTER_THREE
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

#print axioms MasterPackage.AffineNativeProviderStage3V34.NativeAHVRGPProvidersV34.toExplicit
#print axioms MasterPackage.AffineNativeProviderStage3V34.NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V34
#print axioms MasterPackage.AffineNativeProviderStage3V34.NATIVE_MASTER_FRONTIER_STAGE3_V34_CLOSES

end MasterPackage.AffineNativeProviderStage3V34
