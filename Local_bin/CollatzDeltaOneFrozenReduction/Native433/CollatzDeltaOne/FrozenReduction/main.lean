import CollatzDeltaOne.FrozenReduction.Spine.ProjectDensity
import CollatzDeltaOne.FrozenReduction.Spine.Interval
import CollatzDeltaOne.FrozenReduction.Spine.Progressions

/-!
The project supplies the ordinary limit. Banthia's unrounded interval
theorem supplies the finite count. The AP transfer and finite witness
are extra conclusions and do not occur in the proof of main.
-/
namespace CollatzDeltaOne.FrozenReduction
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

theorem all_cutoffs (n : ℕ) (hn : 1 ≤ n) :
    3 * (n+1) ≤ 2^38053 * count n :=
  finite_all (K := 2^38053) (by decide +kernel) interval_bound n hn

theorem finite_witness : FIN := cited_FIN

theorem strengthened :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨δ,_,hu,hd⟩ := Project.density_exists
  exact ⟨δ,hd,progressions_of_density hd,lower_of_band interval_bound hd,hu⟩

theorem main :
    ∃ δ : ℝ, HasDensity δ ∧
      (1 : ℝ) / 2^52860 < (5105969167145296222076024 : ℝ) / 10^15937 ∧
      (5105969167145296222076024 : ℝ) / 10^15937 < δ ∧ δ ≤ 1 :=
  Project.of_interval interval_bound

#print axioms CollatzInterval.fast_count
#print axioms CollatzDeltaOne.FrozenReduction.all_cutoffs
#print axioms CollatzDeltaOne.FrozenReduction.finite_witness
#print axioms CollatzDeltaOne.FrozenReduction.strengthened
#print axioms CollatzDeltaOne.FrozenReduction.main
end CollatzDeltaOne.FrozenReduction
