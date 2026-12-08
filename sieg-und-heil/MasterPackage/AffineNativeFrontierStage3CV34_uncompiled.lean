import MasterPackage.AffineNativePublicClosureStage3BV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineNativeProviderStage3V34

open LanglandsAssembly
open MomentBKQRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open CanonicalAllSectorGPMasterV28
open ReducedCanonicalGPMasterV31
open PublicFrontdoorV31
open NativeCayleyMinimalAX

/-!
# V34 Stage 3C: reduced-provider frontier assembly — UNCOMPILED

This final Stage 3 micro-rib packages the reduced provider data, three GP
coordinates, and the interpolating-series input into one frontier structure,
then applies the Stage 3B public closure.

No native work-pass, certification, database-admission, or binary-publication
claim is attached.
-/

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

#print axioms MasterPackage.AffineNativeProviderStage3V34.NATIVE_MASTER_FRONTIER_STAGE3_V34_CLOSES

end MasterPackage.AffineNativeProviderStage3V34
