import MasterPackage.FiveFormulationsV2

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.GPTraceMomentRib

open SectorIdentity
open FiveFormulations
open MomentBKQRRib

/-!
# GP trace moments -> HVR Hausdorff moments

The GP/HVR bridge should not be an opaque proposition-level equivalence once
both representations are known to be coordinates of the same moment object.

This module separates the remaining content into an exact coordinate
identification.  Given those coordinate equalities, GP trace-moment
convergence and HVR Hausdorff-moment convergence are theoremically equivalent.
-/

/-- Full GP trace-moment tower over the common master sectors. -/
structure GPTraceMomentData where
  traceMoment : MasterSector → ℕ → ℕ → ℝ
  targetTraceMoment : MasterSector → ℕ → ℝ

def GPTraceMomentAt
    (G : GPTraceMomentData)
    (sector : MasterSector) : Prop :=
  ∀ m : ℕ,
    Tendsto (fun r : ℕ => G.traceMoment sector r m)
      atTop (𝓝 (G.targetTraceMoment sector m))

def GPTraceMomentFormulation
    (G : GPTraceMomentData) : Prop :=
  ∀ sector : MasterSector, GPTraceMomentAt G sector

/--
Exact object matching between GP trace moments and HVR Hausdorff moments.
This contains equations of coordinates, not a conjectural logical equivalence.
-/
structure GPTraceHausdorffIdentification
    (G : GPTraceMomentData)
    (M : HausdorffMomentData) : Prop where
  traceMoment_eq :
    ∀ sector r m,
      G.traceMoment sector r m = M.moment sector r m
  targetTraceMoment_eq :
    ∀ sector m,
      G.targetTraceMoment sector m = M.targetMoment sector m

theorem GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (I : GPTraceHausdorffIdentification G M)
    (sector : MasterSector) :
    GPTraceMomentAt G sector ↔ HVRMomentAt M sector := by
  constructor
  · intro h m
    simpa only [
      I.traceMoment_eq sector,
      I.targetTraceMoment_eq sector
    ] using h m
  · intro h m
    have hm := h m
    simpa only [
      ← I.traceMoment_eq sector,
      ← I.targetTraceMoment_eq sector
    ] using hm

/-- Full GP/HVR equivalence after exact coordinate identification. -/
theorem GP_TRACE_MOMENT_IFF_HVR_MOMENT
    (G : GPTraceMomentData)
    (M : HausdorffMomentData)
    (I : GPTraceHausdorffIdentification G M) :
    GPTraceMomentFormulation G ↔ HVRMomentFormulation M := by
  constructor
  · intro h sector
    exact
      (GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT G M I sector).mp
        (h sector)
  · intro h sector
    exact
      (GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT G M I sector).mpr
        (h sector)

#print axioms MasterPackage.GPTraceMomentRib.GP_TRACE_MOMENT_IFF_HVR_MOMENT

end MasterPackage.GPTraceMomentRib
