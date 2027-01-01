import CollatzMonks.CriticalResidue.Spine.Transfer
import CollatzMonks.CriticalResidue.Spine.Interval
import CollatzMonks.CriticalResidue.Spine.Progressions

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000

/-! PreLean r13. Numerical and ordinary endpoints use two proof imports.
Only the exact-deadline field of Conclusion asks for CenteredPrefix. -/

theorem main : ∃ δ : ℝ, Conclusion δ ∧ AllProgressions δ := by
  obtain ⟨δ, ha⟩ := progression_density
  exact ⟨δ, transfer (inclusive ha) (density_upper ha) interval_bound, ha⟩

/-- Standalone statement of the requested two floors and the stronger floor. -/
theorem delta_one_bound :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧ (1 : ℝ) / 2^38052 < δ ∧
      (1 : ℝ) / 2^47401 < ((7580415892662249771641665 : ℕ) : ℝ) / 10^14294 ∧
      ((7580415892662249771641665 : ℕ) : ℝ) / 10^14294 < δ ∧
      (1 : ℝ) / 2^47402 < ((3790207946331124885820832 : ℕ) : ℝ) / 10^14294 ∧
      ((3790207946331124885820832 : ℕ) : ℝ) / 10^14294 < δ := by
  obtain ⟨δ, h, ha⟩ := main
  exact ⟨δ, h.density, ha, h.upper, h.quantitative, h.strictDyadic, h.binary12, h.decimal12,
    h.binaryOrdinary, h.decimalOrdinary⟩

end
end CollatzMonks.CriticalResidue
