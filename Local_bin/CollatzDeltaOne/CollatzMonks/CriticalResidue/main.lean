import CollatzMonks.CriticalResidue.Spine.Native
import CollatzMonks.CriticalResidue.Spine.Interval
import CollatzMonks.CriticalResidue.Spine.Progressions

namespace CollatzMonks.CriticalResidue
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 100000

/-! Lean 4.33.0 port of r13. The full conclusion retains the two external
inputs as premises. The unconditional result is native_result. -/

/-- The finite interval estimate alone gives all of Conclusion, including
the limit on 3j+2. No hypothesis on other progressions is needed. -/
theorem of_interval (hi : IntervalBound (2^38053)) :
    ∃ δ : ℝ, Conclusion δ := by
  obtain ⟨δ, h⟩ := native_result
  exact ⟨δ, transfer h.density h.upper hi⟩

/-- Only the all-progressions extension requires the common limit premise.
Uniqueness identifies its density with the one from the native project. -/
theorem main (hap : ∃ d : ℝ, AllProgressions d) (hi : IntervalBound (2^38053)) :
    ∃ δ : ℝ, Conclusion δ ∧ AllProgressions δ := by
  obtain ⟨δ, h⟩ := of_interval hi
  obtain ⟨d, ha⟩ := hap
  have he : δ = d := tendsto_nhds_unique
    (show Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 δ) from h.density)
    (inclusive ha)
  exact ⟨δ, h, he.symm ▸ ha⟩

/-- The fast count with both deadlines suffices for the interval input. -/
theorem of_fast_count (hap : ∃ d : ℝ, AllProgressions d) (hf : FastCount) :
    ∃ δ : ℝ, Conclusion δ ∧ AllProgressions δ :=
  main hap (interval_bound hf)

theorem delta_one_bound (hap : ∃ d : ℝ, AllProgressions d) (hi : IntervalBound (2^38053)) :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧ (1 : ℝ) / 2^38052 < δ ∧
      (1 : ℝ) / 2^47401 < ((7580415892662249771641665 : ℕ) : ℝ) / 10^14294 ∧
      ((7580415892662249771641665 : ℕ) : ℝ) / 10^14294 < δ ∧
      (1 : ℝ) / 2^47402 < ((3790207946331124885820832 : ℕ) : ℝ) / 10^14294 ∧
      ((3790207946331124885820832 : ℕ) : ℝ) / 10^14294 < δ := by
  obtain ⟨δ, h, ha⟩ := main hap hi
  exact ⟨δ, h.density, ha, h.upper, h.quantitative, h.strictDyadic, h.binary12, h.decimal12,
    h.binaryOrdinary, h.decimalOrdinary⟩

#print axioms native_result
#print axioms positive_on_progressions
#print axioms vanishing_iff_collatz
#print axioms of_interval
#print axioms main
#print axioms of_fast_count
#print axioms delta_one_bound
end
end CollatzMonks.CriticalResidue
