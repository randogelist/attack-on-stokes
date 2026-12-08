import MasterPackage.PublicFrontdoorV19
import MasterPackage.SeriesExpansionBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV20

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open CanonicalGPHVRRib
open CoefficientExpansionBKQRHerglotzRib
open SeriesExpansionBKQRHerglotzRib
open GenuineHerglotz
open MasterObligationsV5
open PublicFrontdoorV19
open NativeCayleyMinimalAX

/-!
# MASTER_PACKAGE exact-series public front door V20

V20 strengthens V19 by requiring that the genuine Herglotz profile and target
are literally the sums of two summable BKQR-coordinate series.  The scaled
reciprocal estimate is now an estimate for the actual series remainder, not
merely an unrelated family of finite approximants.
-/

/-- Public closure together with the exact two-series representation. -/
structure GenuineSeriesExpansionPublicClosureResultV20
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (S : BKQRHerglotzSeriesExpansion
      (derivedBKQRData M) D.toHerglotzData) : Prop where
  closure :
    GenuineCoefficientExpansionPublicClosureResultV19
      U M D AX
  profileSummable :
    ∀ sector r z,
      Summable (fun m : ℕ =>
        S.plusCoeff z m *
          ((derivedBKQRData M).plusMoment sector r m : ℂ)) ∧
      Summable (fun m : ℕ =>
        S.minusCoeff z m *
          ((derivedBKQRData M).minusMoment sector r m : ℂ))
  targetSummable :
    ∀ sector z,
      Summable (fun m : ℕ =>
        S.plusCoeff z m *
          ((derivedBKQRData M).plusTarget sector m : ℂ)) ∧
      Summable (fun m : ℕ =>
        S.minusCoeff z m *
          ((derivedBKQRData M).minusTarget sector m : ℂ))
  profileSeries :
    ∀ sector r z,
      D.profile sector r z =
        coefficientProfileSeries
          (derivedBKQRData M)
          S.plusCoeff S.minusCoeff sector r z
  targetSeries :
    ∀ sector z,
      D.targetProfile sector z =
        coefficientTargetSeries
          (derivedBKQRData M)
          S.plusCoeff S.minusCoeff sector z

/-- Generic genuine-Herglotz closure from an exact summable BKQR series. -/
theorem MASTER_PACKAGE_GENUINE_HERGLOTZ_SERIES_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V20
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
    (BKQR_HERGLOTZ_SERIES :
      BKQRHerglotzSeriesExpansion
        (derivedBKQRData M) D.toHerglotzData) :
    GenuineSeriesExpansionPublicClosureResultV20
      U M D AX BKQR_HERGLOTZ_SERIES := by
  have hclosure :
      GenuineCoefficientExpansionPublicClosureResultV19
        U M D AX :=
    MASTER_PACKAGE_GENUINE_HERGLOTZ_COEFFICIENT_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V19
      U M D AX
      SECTORS
      WX_AHVR_IFF_GP
      BKQR_HERGLOTZ_SAMPLING
      BKQR_HERGLOTZ_SERIES.toCoefficientExpansion
  exact
    ⟨hclosure,
      fun sector r z =>
        ⟨BKQR_HERGLOTZ_SERIES.profile_plus_summable sector r z,
          BKQR_HERGLOTZ_SERIES.profile_minus_summable sector r z⟩,
      fun sector z =>
        ⟨BKQR_HERGLOTZ_SERIES.target_plus_summable sector z,
          BKQR_HERGLOTZ_SERIES.target_minus_summable sector z⟩,
      BKQR_HERGLOTZ_SERIES.profile_eq_series,
      BKQR_HERGLOTZ_SERIES.target_eq_series⟩

/-- Native-Cayley V20 result type. -/
abbrev NativeCayleyGenuineSeriesExpansionPublicClosureResultV20
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (S : BKQRHerglotzSeriesExpansion
      (derivedBKQRData M) D.toHerglotzData) : Prop :=
  GenuineSeriesExpansionPublicClosureResultV20
    U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS S

/-- Current native-Cayley genuine-Herglotz exact-series capstone. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_GENUINE_HERGLOTZ_SERIES_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V20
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
    (BKQR_HERGLOTZ_SERIES :
      BKQRHerglotzSeriesExpansion
        (derivedBKQRData M) D.toHerglotzData) :
    NativeCayleyGenuineSeriesExpansionPublicClosureResultV20
      U M D BKQR_HERGLOTZ_SERIES :=
  MASTER_PACKAGE_GENUINE_HERGLOTZ_SERIES_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V20
    U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    SECTORS
    WX_AHVR_IFF_GP
    BKQR_HERGLOTZ_SAMPLING
    BKQR_HERGLOTZ_SERIES

#print axioms MasterPackage.PublicFrontdoorV20.MASTER_PACKAGE_GENUINE_HERGLOTZ_SERIES_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V20
#print axioms MasterPackage.PublicFrontdoorV20.NATIVE_CAYLEY_MASTER_PACKAGE_GENUINE_HERGLOTZ_SERIES_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V20

end MasterPackage.PublicFrontdoorV20
