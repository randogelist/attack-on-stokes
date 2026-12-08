import MasterPackage.PublicFrontdoorV16

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV8

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open BKQRHerglotzSamplingRib
open CanonicalGPHVRRib
open TruncatedBKQRHerglotzRib
open MasterObligationsV5
open PublicFrontdoorV15
open PublicFrontdoorV16
open NativeCayleyMinimalAX

/-!
# Uniform-truncation MASTER_PACKAGE frontier V8

The one-way BKQR/Herglotz reconstruction provider of V7 has been replaced by
an explicit truncation representation.  Every truncation is finite-coordinate;
the only infinite passage is uniform tail control together with convergence of
the target truncations.  The truncation packet is actual data, so the frontier
lives in `Type`.
-/

structure MASTER_FRONTIER_V8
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
  BKQR_HERGLOTZ_TRUNCATION :
    BKQRHerglotzTruncationRepresentation
      (derivedBKQRData M) HERGLOTZ

/-- Generic V8 frontier closes V16. -/
theorem MASTER_FRONTIER_V8_CLOSES_V16
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_V8 U M HERGLOTZ AX) :
    CanonicalMomentPublicClosureResultV15
      U M HERGLOTZ AX :=
  MASTER_PACKAGE_TRUNCATION_PUBLIC_CONDITIONAL_CLOSURE_V16
    U M HERGLOTZ AX
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.BKQR_HERGLOTZ_SAMPLING
    F.BKQR_HERGLOTZ_TRUNCATION

/-- Current native-Cayley V8 frontier. -/
abbrev NATIVE_CAYLEY_MASTER_FRONTIER_V8
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) :=
  MASTER_FRONTIER_V8
    U M HERGLOTZ NATIVE_CAYLEY_MINIMAL_AX_INPUTS

/-- Native-Cayley V8 frontier closes the current V16 capstone. -/
theorem NATIVE_CAYLEY_MASTER_FRONTIER_V8_CLOSES_V16
    (U : UniversalCompletedLFamily)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (F : NATIVE_CAYLEY_MASTER_FRONTIER_V8 U M HERGLOTZ) :
    NativeCayleyCanonicalMomentPublicClosureResultV15
      U M HERGLOTZ :=
  NATIVE_CAYLEY_MASTER_PACKAGE_TRUNCATION_PUBLIC_CONDITIONAL_CLOSURE_V16
    U M HERGLOTZ
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.BKQR_HERGLOTZ_SAMPLING
    F.BKQR_HERGLOTZ_TRUNCATION

#print axioms MasterPackage.FrontierV8.MASTER_FRONTIER_V8_CLOSES_V16
#print axioms MasterPackage.FrontierV8.NATIVE_CAYLEY_MASTER_FRONTIER_V8_CLOSES_V16

end MasterPackage.FrontierV8
