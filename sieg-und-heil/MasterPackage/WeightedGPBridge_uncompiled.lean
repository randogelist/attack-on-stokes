import MasterPackage.CanonicalAllSectorGPMasterV28

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.WeightedGPBridge_uncompiled

open LanglandsAssembly
open SectorIdentity
open SectorIdentityMinimal
open FiveFormulations
open MomentBKQRRib
open GPTraceMomentRib
open CanonicalGPHVRRib
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28

/-! UNCOMPILED. Nonzero coordinate weights preserve all coordinatewise
convergence. Reciprocal weights remove the constant-one target obstruction
at carrier level only; they do not supply a uniform tail or analytic provider. -/

def scaleHausdorffData (M : HausdorffMomentData) (w : ℕ → ℝ) :
    HausdorffMomentData where
  moment := fun sector r m => w m * M.moment sector r m
  targetMoment := fun sector m => w m * M.targetMoment sector m

theorem HVR_SCALE_IFF
    (M : HausdorffMomentData) (w : ℕ → ℝ)
    (hw : ∀ m, w m ≠ 0) (sector : MasterSector) :
    HVRMomentAt (scaleHausdorffData M w) sector ↔ HVRMomentAt M sector := by
  constructor
  · intro h m
    have h' := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (w m)⁻¹) atTop (𝓝 ((w m)⁻¹))).mul (h m)
    simpa [scaleHausdorffData, ← mul_assoc, hw m] using h'
  · intro h m
    exact tendsto_const_nhds.mul (h m)

theorem GP_SCALE_IFF
    (M : HausdorffMomentData) (w : ℕ → ℝ)
    (hw : ∀ m, w m ≠ 0) (sector : MasterSector) :
    GPTraceMomentAt (gpTraceDataOfHausdorff (scaleHausdorffData M w)) sector ↔
      GPTraceMomentAt (gpTraceDataOfHausdorff M) sector :=
  (CANONICAL_GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT
      (scaleHausdorffData M w) sector).trans
    ((HVR_SCALE_IFF M w hw sector).trans
      (CANONICAL_GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT M sector).symm)

theorem BKQR_SCALE_IFF
    (M : HausdorffMomentData) (w : ℕ → ℝ)
    (hw : ∀ m, w m ≠ 0) :
    BKQRFormulation (derivedBKQRData (scaleHausdorffData M w)) ↔
      BKQRFormulation (derivedBKQRData M) := by
  have h : HVRMomentFormulation (scaleHausdorffData M w) ↔
      HVRMomentFormulation M := by
    constructor
    · intro hS sector
      exact (HVR_SCALE_IFF M w hw sector).mp (hS sector)
    · intro hM sector
      exact (HVR_SCALE_IFF M w hw sector).mpr (hM sector)
  exact (HVR_MOMENT_IFF_DERIVED_BKQR (scaleHausdorffData M w)).symm.trans
    (h.trans (HVR_MOMENT_IFF_DERIVED_BKQR M))

def reciprocalWeight (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

theorem reciprocalWeight_nonzero (m : ℕ) : reciprocalWeight m ≠ 0 := by
  unfold reciprocalWeight
  positivity

theorem WEIGHTED_CANONICAL_GP_IFF_MASTER
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) :
    GPTraceMomentFormulation
      (gpTraceDataOfHausdorff
        (scaleHausdorffData (canonicalAllSectorHausdorffData U AX P)
          reciprocalWeight)) ↔ MASTER_FORMULATION_AHVR_MINIMAL U AX := by
  have h :
      GPTraceMomentFormulation
        (gpTraceDataOfHausdorff
          (scaleHausdorffData (canonicalAllSectorHausdorffData U AX P)
            reciprocalWeight)) ↔ MASTER_FORMULATION_GP_CANONICAL U AX P := by
    constructor
    · intro hW sector
      exact (GP_SCALE_IFF (canonicalAllSectorHausdorffData U AX P)
        reciprocalWeight reciprocalWeight_nonzero sector).mp (hW sector)
    · intro hC sector
      exact (GP_SCALE_IFF (canonicalAllSectorHausdorffData U AX P)
        reciprocalWeight reciprocalWeight_nonzero sector).mpr (hC sector)
  exact h.trans (MASTER_AHVR_IFF_CANONICAL_GP U AX P).symm

theorem weighted_goldbach_plus_target
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U) (m : ℕ) :
    (derivedBKQRData
      (scaleHausdorffData (canonicalAllSectorHausdorffData U AX P)
        reciprocalWeight)).plusTarget .goldbachReflection m =
      reciprocalWeight m := by
  change reciprocalWeight m * (1 : ℝ) = reciprocalWeight m
  exact mul_one _

end MasterPackage.WeightedGPBridge_uncompiled
