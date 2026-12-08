import MasterPackage.PublicFrontdoorV26

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV18

open LanglandsAssembly
open SectorIdentityMinimal
open MomentBKQRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open OnePointSectorGPRib
open AHVRCanonicalGPBridgeV26
open MasterObligationsV5
open PublicFrontdoorV21
open PublicFrontdoorV26
open NativeCayleyMinimalAX

/-!
# Explicit-provider MASTER_PACKAGE frontier V18

No sectorwise AHVR/canonical-GP equivalence remains as an assumption.  The
frontier now exposes the concrete providers themselves.  Since those providers
contain actual task and endpoint data, this frontier is a `Type`-valued
structure rather than a proof-only proposition.
-/

structure MASTER_FRONTIER_V18
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs) where
  SECTORS :
    SixSectorObligationsMinimal U AX
  AHVR_GP_PROVIDERS :
    ExplicitAHVRGPProviders U
  BKQR_HERGLOTZ_INTERPOLATING_SERIES :
    BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData
        (hausdorffWithAllSectorTraces
          AX.AX_CAYLEY_STRUCTURAL U
          AHVR_GP_PROVIDERS.ZERO_LINE_PRESENTATION
          AHVR_GP_PROVIDERS.ONE_POINT_REALIZATION.presentation
          M))
      D.toHerglotzData

/-- Generic V18 frontier closes the generic V26 result. -/
theorem MASTER_FRONTIER_V18_CLOSES_V26
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_V18 U M D AX) :
    GenuineInterpolatingSeriesPublicClosureResultV21
      U
      (hausdorffWithAllSectorTraces
        AX.AX_CAYLEY_STRUCTURAL U
        F.AHVR_GP_PROVIDERS.ZERO_LINE_PRESENTATION
        F.AHVR_GP_PROVIDERS.ONE_POINT_REALIZATION.presentation
        M)
      D
      AX
      F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_EXPLICIT_PROVIDER_PUBLIC_CONDITIONAL_CLOSURE_V26
    U M D AX
    F.SECTORS
    F.AHVR_GP_PROVIDERS
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- Current native-Cayley V18 frontier. -/
abbrev NATIVE_CAYLEY_MASTER_FRONTIER_V18
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData) :=
  MASTER_FRONTIER_V18 U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Native-Cayley V18 frontier closes the current V26 capstone. -/
theorem NATIVE_CAYLEY_MASTER_FRONTIER_V18_CLOSES_V26
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_V18 U M D) :
    NativeCayleyExplicitProviderPublicClosureResultV26
      U M D
      F.AHVR_GP_PROVIDERS
      F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  NATIVE_CAYLEY_MASTER_PACKAGE_EXPLICIT_PROVIDER_PUBLIC_CONDITIONAL_CLOSURE_V26
    U M D
    F.SECTORS
    F.AHVR_GP_PROVIDERS
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

#print axioms MasterPackage.FrontierV18.MASTER_FRONTIER_V18_CLOSES_V26
#print axioms MasterPackage.FrontierV18.NATIVE_CAYLEY_MASTER_FRONTIER_V18_CLOSES_V26

end MasterPackage.FrontierV18
