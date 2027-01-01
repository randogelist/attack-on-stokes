import CollatzDeltaOne.FrozenReduction.Spine.Transfer
import D37DeltaIceHarvestDensity

/-! The only dependency on the proof of the unrounded interval count. -/
namespace CollatzDeltaOne.FrozenReduction
set_option autoImplicit false
set_option exponentiation.threshold 100000

theorem unrounded : Unrounded := CollatzInterval.density

theorem interval_bound : IntervalBound (2^38053) := band_of_unrounded unrounded

theorem all_cutoffs (n : ℕ) (hn : 1 ≤ n) :
    3 * (n+1) ≤ 2^38053 * count n :=
  cutoffs_of_unrounded unrounded n hn

theorem strong_witness (v : ℕ) (hv : 2 ≤ v) :
    2^v ≤ 2^38053 * (timedOdds (2^v) (8*v)).card :=
  timed_of_unrounded unrounded v hv

theorem witness_at (v : ℕ) (hv : 2 ≤ v) : WitnessAt v :=
  witness_of_unrounded unrounded v hv

theorem cited_FIN : FIN := fin_of_unrounded unrounded

theorem ordinary_floor :
    ∃ δ : ℝ, HasDensity δ ∧ (3 : ℝ) / 2^38053 ≤ δ ∧ δ ≤ 1 :=
  floor_of_unrounded unrounded

theorem frozen_density : Frozen := frozen_of_unrounded unrounded

#print axioms CollatzInterval.density
#print axioms all_cutoffs
#print axioms ordinary_floor
#print axioms frozen_density
end CollatzDeltaOne.FrozenReduction
