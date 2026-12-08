import MasterPackage.PublicFrontdoorV20
import MasterPackage.InterpolatingSeriesBKQRHerglotzRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV21

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open CanonicalGPHVRRib
open SeriesExpansionBKQRHerglotzRib
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open MasterObligationsV5
open PublicFrontdoorV20
open NativeCayleyMinimalAX

/-!
# MASTER_PACKAGE interpolating-series public front door V21

V21 removes marked-coordinate sampling as an independent frontier field.  The
coefficient functions themselves satisfy exact Kronecker interpolation laws at
the plus and minus sample points, and those identities theoremically generate
the BKQR sampling packet.
-/

/-- Public closure together with theoremically generated sampling. -/
structure GenuineInterpolatingSeriesPublicClosureResultV21
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (S : BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData M) D.toHerglotzData) : Prop where
  closure :
    GenuineSeriesExpansionPublicClosureResultV20
      U M D AX S.series
  samplingGenerated :
    BKQRHerglotzSamplingRib.BKQRHerglotzSamplingIdentification
      (derivedBKQRData M) D.toHerglotzData
  bkqrHerglotzExact :
    BKQRFormulation (derivedBKQRData M) ↔
      HerglotzFormulation D.toHerglotzData

/-- Generic genuine-Herglotz closure from one interpolating BKQR series. -/
theorem MASTER_PACKAGE_GENUINE_HERGLOTZ_INTERPOLATING_SERIES_PUBLIC_CONDITIONAL_CLOSURE_V21
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (SECTORS : SixSectorObligationsMinimal U AX)
    (WX_AHVR_IFF_GP :
      ∀ sector : MasterSector,
        AHVRSectorStatementMinimal U AX sector ↔
          GPTraceMomentAt (gpTraceDataOfHausdorff M) sector)
    (BKQR_HERGLOTZ_INTERPOLATING_SERIES :
      BKQRHerglotzInterpolatingSeriesExpansion
        (derivedBKQRData M) D.toHerglotzData) :
    GenuineInterpolatingSeriesPublicClosureResultV21
      U M D AX BKQR_HERGLOTZ_INTERPOLATING_SERIES := by
  have hclosure :
      GenuineSeriesExpansionPublicClosureResultV20
        U M D AX BKQR_HERGLOTZ_INTERPOLATING_SERIES.series :=
    MASTER_PACKAGE_GENUINE_HERGLOTZ_SERIES_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V20
      U M D AX
      SECTORS
      WX_AHVR_IFF_GP
      BKQR_HERGLOTZ_INTERPOLATING_SERIES.toSamplingIdentification
      BKQR_HERGLOTZ_INTERPOLATING_SERIES.series
  exact
    ⟨hclosure,
      BKQR_HERGLOTZ_INTERPOLATING_SERIES.toSamplingIdentification,
      BKQR_FORMULATION_IFF_HERGLOTZ_FORMULATION_OF_INTERPOLATING_SERIES
        (derivedBKQRData M)
        D.toHerglotzData
        BKQR_HERGLOTZ_INTERPOLATING_SERIES⟩

/-- Native-Cayley V21 result type. -/
abbrev NativeCayleyGenuineInterpolatingSeriesPublicClosureResultV21
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (S : BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData M) D.toHerglotzData) : Prop :=
  GenuineInterpolatingSeriesPublicClosureResultV21
    U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS S

/-- Current native-Cayley genuine-Herglotz interpolating-series capstone. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_GENUINE_HERGLOTZ_INTERPOLATING_SERIES_PUBLIC_CONDITIONAL_CLOSURE_V21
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
    (BKQR_HERGLOTZ_INTERPOLATING_SERIES :
      BKQRHerglotzInterpolatingSeriesExpansion
        (derivedBKQRData M) D.toHerglotzData) :
    NativeCayleyGenuineInterpolatingSeriesPublicClosureResultV21
      U M D BKQR_HERGLOTZ_INTERPOLATING_SERIES :=
  MASTER_PACKAGE_GENUINE_HERGLOTZ_INTERPOLATING_SERIES_PUBLIC_CONDITIONAL_CLOSURE_V21
    U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    SECTORS
    WX_AHVR_IFF_GP
    BKQR_HERGLOTZ_INTERPOLATING_SERIES

#print axioms MasterPackage.PublicFrontdoorV21.MASTER_PACKAGE_GENUINE_HERGLOTZ_INTERPOLATING_SERIES_PUBLIC_CONDITIONAL_CLOSURE_V21
#print axioms MasterPackage.PublicFrontdoorV21.NATIVE_CAYLEY_MASTER_PACKAGE_GENUINE_HERGLOTZ_INTERPOLATING_SERIES_PUBLIC_CONDITIONAL_CLOSURE_V21

end MasterPackage.PublicFrontdoorV21
