import MasterPackage.PublicFrontdoorV19

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV11

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open CanonicalGPHVRRib
open CoefficientExpansionBKQRHerglotzRib
open GenuineHerglotz
open MasterObligationsV5
open PublicFrontdoorV19
open NativeCayleyMinimalAX

/-!
# Explicit coefficient-expansion MASTER_PACKAGE frontier V11

The BKQR/Herglotz truncations are now generated definitionally from one visible
plus/minus coefficient expansion. The only analytic fields on that edge are the
scaled reciprocal remainder estimates for the profile and target.  The
coefficient expansion is actual data, so this frontier lives in `Type`.
-/

structure MASTER_FRONTIER_V11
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
  BKQR_HERGLOTZ_EXPANSION :
    BKQRHerglotzCoefficientExpansion
      (derivedBKQRData M) D.toHerglotzData

/-- Generic V11 frontier closes the generic V19 result. -/
theorem MASTER_FRONTIER_V11_CLOSES_V19
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_V11 U M D AX) :
    GenuineCoefficientExpansionPublicClosureResultV19
      U M D AX :=
  MASTER_PACKAGE_GENUINE_HERGLOTZ_COEFFICIENT_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V19
    U M D AX
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.BKQR_HERGLOTZ_SAMPLING
    F.BKQR_HERGLOTZ_EXPANSION

/-- Current native-Cayley V11 frontier. -/
abbrev NATIVE_CAYLEY_MASTER_FRONTIER_V11
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData) :=
  MASTER_FRONTIER_V11
    U M D NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Native-Cayley V11 frontier closes the current V19 capstone. -/
theorem NATIVE_CAYLEY_MASTER_FRONTIER_V11_CLOSES_V19
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (D : GenuineHerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_V11 U M D) :
    NativeCayleyGenuineCoefficientExpansionPublicClosureResultV19
      U M D :=
  NATIVE_CAYLEY_MASTER_PACKAGE_GENUINE_HERGLOTZ_COEFFICIENT_EXPANSION_PUBLIC_CONDITIONAL_CLOSURE_V19
    U M D
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.BKQR_HERGLOTZ_SAMPLING
    F.BKQR_HERGLOTZ_EXPANSION

#print axioms MasterPackage.FrontierV11.MASTER_FRONTIER_V11_CLOSES_V19
#print axioms MasterPackage.FrontierV11.NATIVE_CAYLEY_MASTER_FRONTIER_V11_CLOSES_V19

end MasterPackage.FrontierV11
