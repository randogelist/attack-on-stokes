import MasterPackage.PublicFrontdoorV13

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FrontierV5

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open FiveFormulationsV4
open BKQRHerglotzSamplingRib
open MasterObligationsV5
open PublicFrontdoorV13

/-!
# Sampled-Herglotz MASTER_PACKAGE frontier V5

V5 is the obligation normal form for PublicFrontdoorV13.  Compared with V4,
the opaque BKQR/Herglotz equivalence has been split into:

* exact marked-coordinate sampling equalities;
* one one-way analytic reconstruction provider BKQR -> Herglotz.

The reverse implication is no longer a frontier field.
-/

structure MASTER_FRONTIER_V5
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (AX : MinimalAXInputs) : Prop where
  SECTORS :
    SixSectorObligationsMinimal U AX
  WX_AHVR_IFF_GP :
    ∀ sector : MasterSector,
      AHVRSectorStatementMinimal U AX sector ↔
        GPTraceMomentAt G sector
  GP_HVR_IDENTIFICATION :
    GPTraceHausdorffIdentification G M
  BKQR_HERGLOTZ_SAMPLING :
    BKQRHerglotzSamplingIdentification
      (derivedBKQRData M) HERGLOTZ
  WX_BKQR_TO_HERGLOTZ :
    BKQRToHerglotzReconstruction
      (derivedBKQRData M) HERGLOTZ

/-- The V5 frontier closes the generic V13 public result. -/
theorem MASTER_FRONTIER_V5_CLOSES_V13
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (AX : MinimalAXInputs)
    (F : MASTER_FRONTIER_V5 U G M HERGLOTZ AX) :
    SampledHerglotzPublicClosureResultV13
      U G M HERGLOTZ AX :=
  MASTER_PACKAGE_SAMPLED_HERGLOTZ_PUBLIC_CONDITIONAL_CLOSURE_V13
    U G M HERGLOTZ AX
    F.SECTORS
    F.WX_AHVR_IFF_GP
    F.GP_HVR_IDENTIFICATION
    F.BKQR_HERGLOTZ_SAMPLING
    F.WX_BKQR_TO_HERGLOTZ

/-- Registered specialization fixing only the structural Cayley endpoint. -/
abbrev REGISTERED_MASTER_FRONTIER_V5
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData) : Prop :=
  MASTER_FRONTIER_V5
    U G M HERGLOTZ REGISTERED_MINIMAL_AX_INPUTS

/-- Registered V5 frontier closes the registered V13 result. -/
theorem REGISTERED_MASTER_FRONTIER_V5_CLOSES_V13
    (U : UniversalCompletedLFamily)
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (HERGLOTZ : HerglotzData)
    (F : REGISTERED_MASTER_FRONTIER_V5 U G M HERGLOTZ) :
    RegisteredSampledHerglotzPublicClosureResultV13
      U G M HERGLOTZ :=
  MASTER_FRONTIER_V5_CLOSES_V13
    U G M HERGLOTZ REGISTERED_MINIMAL_AX_INPUTS F

#print axioms MasterPackage.FrontierV5.MASTER_FRONTIER_V5_CLOSES_V13
#print axioms MasterPackage.FrontierV5.REGISTERED_MASTER_FRONTIER_V5_CLOSES_V13

end MasterPackage.FrontierV5
