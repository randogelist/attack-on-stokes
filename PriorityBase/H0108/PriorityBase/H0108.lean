import NSEABReduction

/-! H0108 reduces the fixed-positive-viscosity domain equivalence to two obstruction transfers. -/

namespace PriorityBase

open MethbokeAddon
open MethbokeAddon.NSEABReduction

theorem nseAB_iff_two_obstruction_transfers (ν : ℝ) (hν : 0 < ν) :
    (R3Ehrenfest.NSE_A ν ↔ EhrenfestObstruction.NSE_B ν) ↔
      ((WholeSpaceObstruction ν → PeriodicObstruction ν) ∧
       (PeriodicObstruction ν → WholeSpaceObstruction ν)) := by
  constructor
  · intro domains
    have transfers := (equivalence_iff_obstruction_transfer ν hν).mp domains
    exact ⟨transfers.mp, transfers.mpr⟩
  · intro transfers
    exact (equivalence_iff_obstruction_transfer ν hν).mpr ⟨transfers.1, transfers.2⟩

end PriorityBase
