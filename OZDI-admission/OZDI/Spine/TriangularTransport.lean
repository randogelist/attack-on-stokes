import Mathlib

namespace OZDI

/-- The nonzero diagonal of a triangular scalar transport permits recovery. -/
theorem triangular_recover (a b x y : ℝ)
    (ha : a ≠ 0) (h : y = a * x + b) :
    x = (y - b) / a := by
  apply (eq_div_iff ha).2
  rw [h]
  ring

end OZDI
