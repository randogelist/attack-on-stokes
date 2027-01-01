import CollatzDeltaOne.JointCharges.Unconditional.Spine.Limit
import CollatzDeltaOne.JointCharges.Unconditional.Spine.Interval

/-! The limiting proportion of positive starts which ever reach one
under the ordinary Collatz map, with no hypothesis on their clock. -/
namespace CollatzDeltaOne.JointCharges.Unconditional
set_option autoImplicit false
set_option exponentiation.threshold 100000

theorem main :
    ∃ δ : ℝ, HasDensity δ ∧ (3 : ℝ) / 2^38053 ≤ δ ∧ δ ≤ 1 :=
  of_band interval_bound

#print axioms CollatzDeltaOne.JointCharges.Unconditional.all_cutoffs
#print axioms CollatzDeltaOne.JointCharges.Unconditional.main

end CollatzDeltaOne.JointCharges.Unconditional
