import Mathlib

namespace OZDI

-- Finite positive-weight witness. The native infinite-series identification
-- and existence of a separating support point are separate obligations.
theorem weighted_square_positive {ι : Type*} (s : Finset ι)
    (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (i : ι) (hi : i ∈ s) (hwi : 0 < w i) (hfi : f i ≠ 0) :
    0 < ∑ j ∈ s, w j * (f j)^2 := by
  classical
  have hp : 0 < w i * (f i)^2 :=
    mul_pos hwi (sq_pos_of_ne_zero hfi)
  exact lt_of_lt_of_le hp (Finset.single_le_sum
    (fun j hj => mul_nonneg (hw j hj) (sq_nonneg (f j))) hi)

end OZDI
