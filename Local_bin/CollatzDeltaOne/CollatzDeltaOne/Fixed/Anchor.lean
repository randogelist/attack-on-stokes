import CollatzDeltaOne.Fixed.main
import CollatzDeltaOne.Fixed.Spine.Anchor

/-! The numerical anchor and the remaining one-sided arithmetic bound. -/
namespace CollatzDeltaOne.Fixed
open Inverse
set_option autoImplicit false

theorem delta_gt_twentieth (hd : DropBound) : 1 / 20 < deltaOne := by
  have hh := of_drops signed_limit_at_one hd
  rwa [mul_div_cancel_right₀ _ drift_pos.ne'] at hh

theorem positive_of_drops (hd : DropBound) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY :=
  positive_iff.mpr (lt_trans (by norm_num : (0 : ℝ) < 1 / 20) (delta_gt_twentieth hd))

/-- A small density would force a violation at one of the specified cuts. -/
theorem obstruction (hs : deltaOne ≤ 1 / 20) :
    ∃ k : ℕ, 13 / (((7+k : ℕ) : ℝ) + 1)^3 <
      signed (anchorCut k) - signed (anchorCut (k+1)) := by
  by_contra! h
  exact (not_lt_of_ge hs) (delta_gt_twentieth h)

#print axioms anchor_gap
#print axioms delta_gt_twentieth
#print axioms obstruction

end CollatzDeltaOne.Fixed
