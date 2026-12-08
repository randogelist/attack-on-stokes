import MasterPackage.PublicFrontdoorV17
import MasterPackage.CoefficientExpansionBKQRHerglotzRib
import MasterPackage.GenuineHerglotzData

set_option autoImplicit false
noncomputable section

namespace MasterPackage.PublicFrontdoorV19

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open CanonicalGPHVRRib
open TailMajorantBKQRHerglotzRib
open ScaledReciprocalTailBKQRHerglotzRib
open CoefficientExpansionBKQRHerglotzRib
open GenuineHerglotz
open MasterObligationsV5
open PublicFrontdoorV15
open PublicFrontdoorV17
open NativeCayleyMinimalAX

/-!
# MASTER_PACKAGE explicit coefficient-expansion public front door V19

V19 removes two arbitrary choices from the Herglotz reconstruction boundary:

* finite profiles are no longer supplied independently of their BKQR
  representation; they are definitionally the first `N` terms of one visible
  plus/minus coefficient expansion;
* the remainder estimate uses the flexible rate `C / (N + 1)` with one visible
  nonnegative constant instead of the normalized constant `1`.

The target and approximating profiles retain the genuine upper-half-plane
analyticity and positivity semantics introduced in V18.
-/

/-- Current public result with genuine Herglotz semantics and explicit coefficients. -/
structure GenuineCoefficientExpansionPublicClosureResultV19
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs) : Prop where
  closure :
    CanonicalMomentPublicClosureResultV15
      U M D.toHerglotzData AX
  profileGenuine :
    ∀ sector r,
      AnalyticOnNhd ℂ (D.profile sector r) upperHalfPlane ∧
        ∀ z, z ∈ upperHalfPlane →
          0 ≤ (D.profile sector r z).im
  targetGenuine :
    ∀ sector,
      AnalyticOnNhd ℂ (D.targetProfile sector) upperHalfPlane ∧
        ∀ z, z ∈ upperHalfPlane →
          0 ≤ (D.targetProfile sector z).im

/-- Generic genuine-Herglotz closure from one explicit BKQR coefficient expansion. -/
theorem MASTER_PACKAGE_GENUINE_HERGLOTZ_COEFFICIENT_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V19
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
    (BKQR_HERGLOTZ_EXPANSION :
      BKQRHerglotzCoefficientExpansion
        (derivedBKQRData M) D.toHerglotzData) :
    GenuineCoefficientExpansionPublicClosureResultV19
      U M D AX := by
  have hclosure :
      CanonicalMomentPublicClosureResultV15
        U M D.toHerglotzData AX :=
    MASTER_PACKAGE_TAIL_MAJORANT_PUBLIC_CONDITIONAL_CLOSURE_V17
      U M D.toHerglotzData AX
      SECTORS
      WX_AHVR_IFF_GP
      BKQR_HERGLOTZ_SAMPLING
      BKQR_HERGLOTZ_EXPANSION.toScaledReciprocalTailRepresentation
        .toTailMajorantRepresentation
  exact
    ⟨hclosure,
      fun sector r =>
        ⟨D.profile_analytic sector r,
          D.profile_im_nonneg sector r⟩,
      fun sector =>
        ⟨D.target_analytic sector,
          D.target_im_nonneg sector⟩⟩

/-- Native-Cayley V19 result type. -/
abbrev NativeCayleyGenuineCoefficientExpansionPublicClosureResultV19
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData) : Prop :=
  GenuineCoefficientExpansionPublicClosureResultV19
    U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Current native-Cayley genuine-Herglotz coefficient-expansion capstone. -/
theorem NATIVE_CAYLEY_MASTER_PACKAGE_GENUINE_HERGLOTZ_COEFFICIENT_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V19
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
    (BKQR_HERGLOTZ_EXPANSION :
      BKQRHerglotzCoefficientExpansion
        (derivedBKQRData M) D.toHerglotzData) :
    NativeCayleyGenuineCoefficientExpansionPublicClosureResultV19
      U M D :=
  MASTER_PACKAGE_GENUINE_HERGLOTZ_COEFFICIENT_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V19
    U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS
    SECTORS
    WX_AHVR_IFF_GP
    BKQR_HERGLOTZ_SAMPLING
    BKQR_HERGLOTZ_EXPANSION

#print axioms MasterPackage.PublicFrontdoorV19.MASTER_PACKAGE_GENUINE_HERGLOTZ_COEFFICIENT_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V19
#print axioms MasterPackage.PublicFrontdoorV19.NATIVE_CAYLEY_MASTER_PACKAGE_GENUINE_HERGLOTZ_COEFFICIENT_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V19

end MasterPackage.PublicFrontdoorV19
