import MasterPackage.PublicFrontdoorV21

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV13

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open CanonicalGPHVRRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open MasterObligationsV5
open PublicFrontdoorV21
open NativeCayleyMinimalAX

/-!
# Interpolating-series MASTER_PACKAGE frontier V13

The BKQR/Herglotz sampling packet is no longer an independent obligation.  One
interpolating series object contains the exact series, summability, scaled tail
bounds, and Kronecker coefficient laws that generate sampling theoremically.
Because the packet contains that actual series object, the frontier lives in
`Type`.
-/

structure MASTER_FRONTIER_V13
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs) where
  SECTORS :
    SixSectorObligationsMinimal U AX
  WX_AHVR_IFF_GP :
    ∀ sector : MasterSector,
      AHVRSectorStatementMinimal U AX sector ↔
        GPTraceMomentAt (gpTraceDataOfHausdorff M) sector
  BKQR_HERGLOTZ_INTERPOLATING_SERIES :
    BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData M) D.toHerglotzData

/-- Generic V13 frontier closes the generic V21 result. -/
theorem MASTER_FRONTIER_V13_CLOSES_V21
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_V13 U M D AX) :
    GenuineInterpolatingSeriesPublicClosureResultV21
      U M D AX F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_GENUINE_HERGLOTZ_INTERPOLATING_SERIES_PUBLIC_CONDITIONAL_CLOSURE_V21
    U M D AX
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

/-- Current native-Cayley V13 frontier. -/
abbrev NATIVE_CAYLEY_MASTER_FRONTIER_V13
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData) :=
  MASTER_FRONTIER_V13
    U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Native-Cayley V13 frontier closes the current V21 capstone. -/
theorem NATIVE_CAYLEY_MASTER_FRONTIER_V13_CLOSES_V21
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_V13 U M D) :
    NativeCayleyGenuineInterpolatingSeriesPublicClosureResultV21
      U M D F.BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  NATIVE_CAYLEY_MASTER_PACKAGE_GENUINE_HERGLOTZ_INTERPOLATING_SERIES_PUBLIC_CONDITIONAL_CLOSURE_V21
    U M D
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.BKQR_HERGLOTZ_INTERPOLATING_SERIES

#print axioms MasterPackage.FrontierV13.MASTER_FRONTIER_V13_CLOSES_V21
#print axioms MasterPackage.FrontierV13.NATIVE_CAYLEY_MASTER_FRONTIER_V13_CLOSES_V21

end MasterPackage.FrontierV13
