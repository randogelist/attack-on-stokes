import MasterPackage.AffineSingularSeriesConvergenceV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineNativeProviderV34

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
open NativeStrippingFrontdoorV33
open AffineSingularSeriesConvergenceV34

/-!
# V34 provider reduction

The canonical carrier is unchanged. Its old AFFINE_SINGULAR_SERIES field
is reconstructed from native arithmetic. The two data fields, a universal
zero presentation and the character-wise one-point realization, remain.
This is source preparation, not a native work pass.
-/

/-- Actual data remaining in the V26 provider packet. -/
structure NativeAHVRGPProvidersV34 (U : UniversalCompletedLFamily) where
  ZERO_LINE_PRESENTATION : ZeroLineTaskPresentation U
  ONE_POINT_REALIZATION : OnePointGPRealization

/-- Reuse the exact V26 carrier rather than defining a new GP tower. -/
def NativeAHVRGPProvidersV34.toExplicit
    {U : UniversalCompletedLFamily} (P : NativeAHVRGPProvidersV34 U) :
    ExplicitAHVRGPProviders U where
  ZERO_LINE_PRESENTATION := P.ZERO_LINE_PRESENTATION
  ONE_POINT_REALIZATION := P.ONE_POINT_REALIZATION
  AFFINE_SINGULAR_SERIES := NATIVE_AFFINE_SINGULAR_SERIES_SECTOR

/-- The native-Cayley three-coordinate closure with reduced provider data. -/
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
    U D P.toExplicit NATIVE_AFFINE_STRIPPING_OF_GENUINE_CONVERGENCE
    GP_MASTER_THREE BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- Remaining public frontier: two data fields plus the same three GP
    coordinates and the genuine interpolating series. -/
structure NATIVE_MASTER_FRONTIER_V34
    (U : UniversalCompletedLFamily) (D : GenuineHerglotzData) where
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

theorem NATIVE_MASTER_FRONTIER_V34_CLOSES
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (F : NATIVE_MASTER_FRONTIER_V34 U D) :
    NativeCayleyThreeSectorGPPublicClosureResultV31
      U D F.PROVIDERS.toExplicit F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V34
    U D F.PROVIDERS F.GP_MASTER_THREE F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

end MasterPackage.AffineNativeProviderV34

#print axioms MasterPackage.AffineNativeProviderV34.NativeAHVRGPProvidersV34.toExplicit
#print axioms MasterPackage.AffineNativeProviderV34.NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V34
#print axioms MasterPackage.AffineNativeProviderV34.NATIVE_MASTER_FRONTIER_V34_CLOSES
