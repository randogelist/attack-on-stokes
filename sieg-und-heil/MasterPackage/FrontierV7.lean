import MasterPackage.PublicFrontdoorV15

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV7

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open CanonicalGPHVRRib
open MasterObligationsV5
open PublicFrontdoorV15
open NativeCayleyMinimalAX

/-!
# Canonical-moment MASTER_PACKAGE frontier V7

V7 removes the GP/HVR identification obligation entirely by deriving GP from
the common Hausdorff moment tower.  The active frontier now has four groups.
-/

structure MASTER_FRONTIER_V7
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (AX : MinimalAXInputs) : Prop where
  SECTORS :
    SixSectorObligationsMinimal U AX
  WX_AHVR_IFF_GP :
    ∀ sector : MasterSector,
      AHVRSectorStatementMinimal U AX sector ↔
        GPTraceMomentAt (gpTraceDataOfHausdorff M) sector
  BKQR_HERGLOTZ_SAMPLING :
    BKQRHerglotzSamplingIdentification
      (derivedBKQRData M) HERGLOTZ
  WX_BKQR_TO_HERGLOTZ :
    BKQRToHerglotzReconstruction
      (derivedBKQRData M) HERGLOTZ

/-- Generic V7 frontier closes the generic V15 result. -/
theorem MASTER_FRONTIER_V7_CLOSES_V15
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_V7 U M HERGLOTZ AX) :
    CanonicalMomentPublicClosureResultV15
      U M HERGLOTZ AX :=
  MASTER_PACKAGE_CANONICAL_MOMENT_PUBLIC_CONDITIONAL_CLOSURE_V15
    U M HERGLOTZ AX
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.BKQR_HERGLOTZ_SAMPLING
    F.WX_BKQR_TO_HERGLOTZ

/-- Current native-Cayley V7 frontier. -/
abbrev NATIVE_CAYLEY_MASTER_FRONTIER_V7
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) : Prop :=
  MASTER_FRONTIER_V7
    U M HERGLOTZ NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Native-Cayley V7 frontier closes the current V15 capstone. -/
theorem NATIVE_CAYLEY_MASTER_FRONTIER_V7_CLOSES_V15
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_V7 U M HERGLOTZ) :
    NativeCayleyCanonicalMomentPublicClosureResultV15
      U M HERGLOTZ :=
  NATIVE_CAYLEY_MASTER_PACKAGE_CANONICAL_MOMENT_PUBLIC_CONDITIONAL_CLOSURE_V15
    U M HERGLOTZ
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.BKQR_HERGLOTZ_SAMPLING
    F.WX_BKQR_TO_HERGLOTZ

#print axioms MasterPackage.FrontierV7.MASTER_FRONTIER_V7_CLOSES_V15
#print axioms MasterPackage.FrontierV7.NATIVE_CAYLEY_MASTER_FRONTIER_V7_CLOSES_V15

end MasterPackage.FrontierV7
