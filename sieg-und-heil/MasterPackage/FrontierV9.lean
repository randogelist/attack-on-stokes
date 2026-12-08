import MasterPackage.PublicFrontdoorV17

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV9

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open CanonicalGPHVRRib
open TailMajorantBKQRHerglotzRib
open MasterObligationsV5
open PublicFrontdoorV15
open PublicFrontdoorV17
open NativeCayleyMinimalAX

/-!
# Scalar-tail MASTER_PACKAGE frontier V9

The infinite BKQR/Herglotz passage is now represented by one finite-coordinate
truncation family and one scalar error sequence controlling the full profile
and target tails.  The tail representation is actual data, so this frontier
lives in `Type`.
-/

structure MASTER_FRONTIER_V9
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (AX : MinimalAXInputs) where
  SECTORS :
    SixSectorObligationsMinimal U AX
  WX_AHVR_IFF_GP :
    ∀ sector : MasterSector,
      AHVRSectorStatementMinimal U AX sector ↔
        GPTraceMomentAt (gpTraceDataOfHausdorff M) sector
  BKQR_HERGLOTZ_SAMPLING :
    BKQRHerglotzSamplingIdentification
      (derivedBKQRData M) HERGLOTZ
  BKQR_HERGLOTZ_TAIL :
    BKQRHerglotzTailMajorantRepresentation
      (derivedBKQRData M) HERGLOTZ

/-- Generic V9 frontier closes V17. -/
theorem MASTER_FRONTIER_V9_CLOSES_V17
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_V9 U M HERGLOTZ AX) :
    CanonicalMomentPublicClosureResultV15
      U M HERGLOTZ AX :=
  MASTER_PACKAGE_TAIL_MAJORANT_PUBLIC_CONDITIONAL_CLOSURE_V17
    U M HERGLOTZ AX
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.BKQR_HERGLOTZ_SAMPLING
    F.BKQR_HERGLOTZ_TAIL

/-- Current native-Cayley V9 frontier. -/
abbrev NATIVE_CAYLEY_MASTER_FRONTIER_V9
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) :=
  MASTER_FRONTIER_V9
    U M HERGLOTZ NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Native-Cayley V9 frontier closes the current V17 capstone. -/
theorem NATIVE_CAYLEY_MASTER_FRONTIER_V9_CLOSES_V17
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_V9 U M HERGLOTZ) :
    NativeCayleyCanonicalMomentPublicClosureResultV15
      U M HERGLOTZ :=
  NATIVE_CAYLEY_MASTER_PACKAGE_TAIL_MAJORANT_PUBLIC_CONDITIONAL_CLOSURE_V17
    U M HERGLOTZ
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.BKQR_HERGLOTZ_SAMPLING
    F.BKQR_HERGLOTZ_TAIL

#print axioms MasterPackage.FrontierV9.MASTER_FRONTIER_V9_CLOSES_V17
#print axioms MasterPackage.FrontierV9.NATIVE_CAYLEY_MASTER_FRONTIER_V9_CLOSES_V17

end MasterPackage.FrontierV9
