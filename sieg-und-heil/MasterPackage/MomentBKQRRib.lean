import MasterPackage.FiveFormulations

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.MomentBKQRRib

open SectorIdentity
open FiveFormulations

/-!
# Theoremic HVR/BKQR rib from one Hausdorff moment tower

A common moment model removes one conjectural representation edge.

The HVR-moment formulation asks for convergence of every Hausdorff moment.
The derived BKQR plus tower is exactly that moment tower, while the BKQR minus
tower is its first forward difference. Therefore the two formulations are
equivalent by elementary limit arithmetic.
-/

/-- One common Hausdorff moment tower over all master sectors. -/
structure HausdorffMomentData where
  moment : MasterSector → ℕ → ℕ → ℝ
  targetMoment : MasterSector → ℕ → ℝ

/-- Full moment convergence in one sector. -/
def HVRMomentAt
    (D : HausdorffMomentData)
    (sector : MasterSector) : Prop :=
  ∀ m : ℕ,
    Tendsto (fun r : ℕ => D.moment sector r m)
      atTop (𝓝 (D.targetMoment sector m))

/-- Full moment convergence over every master sector. -/
def HVRMomentFormulation
    (D : HausdorffMomentData) : Prop :=
  ∀ sector : MasterSector, HVRMomentAt D sector

/-- BKQR two-tower data canonically derived from the same moment family. -/
def derivedBKQRData
    (D : HausdorffMomentData) : BKQRData where
  plusMoment := D.moment
  minusMoment := fun sector r m =>
    D.moment sector r m - D.moment sector r (m + 1)
  plusTarget := D.targetMoment
  minusTarget := fun sector m =>
    D.targetMoment sector m - D.targetMoment sector (m + 1)

/-- Full HVR moment convergence implies both BKQR towers. -/
theorem HVR_MOMENT_TO_DERIVED_BKQR
    (D : HausdorffMomentData)
    (h : HVRMomentFormulation D) :
    BKQRFormulation (derivedBKQRData D) := by
  intro sector m
  constructor
  · exact h sector m
  · exact (h sector m).sub (h sector (m + 1))

/-- The BKQR plus tower recovers the original HVR moment tower. -/
theorem DERIVED_BKQR_TO_HVR_MOMENT
    (D : HausdorffMomentData)
    (h : BKQRFormulation (derivedBKQRData D)) :
    HVRMomentFormulation D := by
  intro sector m
  exact (h sector m).1

/-- The HVR/BKQR rib is theoremic for a common Hausdorff moment model. -/
theorem HVR_MOMENT_IFF_DERIVED_BKQR
    (D : HausdorffMomentData) :
    HVRMomentFormulation D ↔
      BKQRFormulation (derivedBKQRData D) := by
  constructor
  · exact HVR_MOMENT_TO_DERIVED_BKQR D
  · exact DERIVED_BKQR_TO_HVR_MOMENT D

#print axioms MasterPackage.MomentBKQRRib.HVR_MOMENT_IFF_DERIVED_BKQR

end MasterPackage.MomentBKQRRib
