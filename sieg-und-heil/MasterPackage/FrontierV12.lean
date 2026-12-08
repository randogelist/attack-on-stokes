import MasterPackage.PublicFrontdoorV20

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV12

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open CanonicalGPHVRRib
open SeriesExpansionBKQRHerglotzRib
open GenuineHerglotz
open MasterObligationsV5
open PublicFrontdoorV20
open NativeCayleyMinimalAX

/-!
# Exact-series MASTER_PACKAGE frontier V12

The BKQR/Herglotz profile is now required to be the literal sum of two summable
coordinate series.  The only remainder assumption is the scaled reciprocal
bound for the actual series tails.  The series packet is actual data, so this
frontier lives in `Type`.
-/

structure MASTER_FRONTIER_V12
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
  BKQR_HERGLOTZ_SAMPLING :
    BKQRHerglotzSamplingIdentification
      (derivedBKQRData M) D.toHerglotzData
  BKQR_HERGLOTZ_SERIES :
    BKQRHerglotzSeriesExpansion
      (derivedBKQRData M) D.toHerglotzData

/-- Generic V12 frontier closes the generic V20 result. -/
theorem MASTER_FRONTIER_V12_CLOSES_V20
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_V12 U M D AX) :
    GenuineSeriesExpansionPublicClosureResultV20
      U M D AX F.BKQR_HERGLOTZ_SERIES :=
  MASTER_PACKAGE_GENUINE_HERGLOTZ_SERIES_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V20
    U M D AX
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.BKQR_HERGLOTZ_SAMPLING
    F.BKQR_HERGLOTZ_SERIES

/-- Current native-Cayley V12 frontier. -/
abbrev NATIVE_CAYLEY_MASTER_FRONTIER_V12
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData) :=
  MASTER_FRONTIER_V12
    U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Native-Cayley V12 frontier closes the current V20 capstone. -/
theorem NATIVE_CAYLEY_MASTER_FRONTIER_V12_CLOSES_V20
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_V12 U M D) :
    NativeCayleyGenuineSeriesExpansionPublicClosureResultV20
      U M D F.BKQR_HERGLOTZ_SERIES :=
  NATIVE_CAYLEY_MASTER_PACKAGE_GENUINE_HERGLOTZ_SERIES_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V20
    U M D
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.BKQR_HERGLOTZ_SAMPLING
    F.BKQR_HERGLOTZ_SERIES

#print axioms MasterPackage.FrontierV12.MASTER_FRONTIER_V12_CLOSES_V20
#print axioms MasterPackage.FrontierV12.NATIVE_CAYLEY_MASTER_FRONTIER_V12_CLOSES_V20

end MasterPackage.FrontierV12
