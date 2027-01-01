import CollatzDeltaOne.FrozenReduction.Spine.Transfer
import CollatzDeltaOne.FrozenReduction.Spine.Progressions
import CollatzDeltaOne.FrozenReduction.Unconditional.main

/-!
Expose the part of the proof that does not require the interval tables.
The AP result below uses the independent r4 floor. The two stronger
transfers keep their numerical assumptions visible.
-/
namespace CollatzDeltaOne.FrozenReduction.NativePrefix
open CollatzDeltaOne.PrimeTransfer.Prices
open CollatzDeltaOne.Positive.Windows
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

theorem count_agrees (n : ℕ) : CollatzInterval.D n = Intervals.D n := rfl

theorem of_cofinal
    (hc : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 6*n ≤ 2^52861 * CollatzInterval.D (6*n)) :
    Frozen := by
  apply CollatzDeltaOne.FrozenReduction.Prefix.of_cofinal
  simpa only [count_agrees] using hc

theorem project_progressions :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧
      1 / (10:ℝ)^((10:ℕ)^257645477803412276883) < δ ∧
      RampBound.bound ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨δ,hd,hl,_,hr,hu⟩ := CollatzDeltaOne.FrozenReduction.Unconditional.main
  exact ⟨δ,hd,progressions_of_density hd,hl,hr,hu⟩

theorem of_unrounded (h : Unrounded) :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨δ,hd,hl,hu⟩ := floor_of_unrounded h
  exact ⟨δ,hd,progressions_of_density hd,hl,hu⟩

#print axioms count_agrees
#print axioms project_progressions
#print axioms of_cofinal
#print axioms of_unrounded
#print axioms frozen_of_unrounded
#print axioms fin_of_unrounded
end CollatzDeltaOne.FrozenReduction.NativePrefix
