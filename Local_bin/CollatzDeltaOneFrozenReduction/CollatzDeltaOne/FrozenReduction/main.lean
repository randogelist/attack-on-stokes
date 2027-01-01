import CollatzDeltaOne.FrozenReduction.Spine.Arithmetic
import CollatzDeltaOne.FrozenReduction.Spine.Interval
import CollatzDeltaOne.FrozenReduction.Spine.Progressions

/-!
FrozenReduction r1. The proof of density uses the stable-set specialization.
The bound uses the unrounded interval theorem on the actual ordinary map.
The separate theorem finite_witness is obtained from the cited interval count.
-/
namespace CollatzDeltaOne.FrozenReduction
set_option autoImplicit false
set_option exponentiation.threshold 100000

/-- All positive integer cutoffs, including one, two, and three. -/
theorem all_cutoffs (n : ℕ) (hn : 1 ≤ n) :
    3 * (n+1) ≤ 2^38053 * count n :=
  finite_all (K := 2^38053) (by decide +kernel) interval_bound n hn

theorem finite_witness : FIN := cited_FIN

/-- The factor three and the common density on each fixed residue class. -/
theorem strengthened :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨δ, ha⟩ := progression_density
  have hd := inclusive ha
  exact ⟨δ, hd, ha, lower_of_band interval_bound hd, upper ha⟩

/-- The literal strict comparisons from the frozen statement. -/
theorem main :
    ∃ δ : ℝ, HasDensity δ ∧
      (1 : ℝ) / 2^52860 < (5105969167145296222076024 : ℝ) / 10^15937 ∧
      (5105969167145296222076024 : ℝ) / 10^15937 < δ ∧ δ ≤ 1 := by
  obtain ⟨δ, hd, _, hl, hu⟩ := strengthened
  exact ⟨δ, hd, dyadic_lt_frozen, frozen_lt_interval.trans_le hl, hu⟩

end CollatzDeltaOne.FrozenReduction
