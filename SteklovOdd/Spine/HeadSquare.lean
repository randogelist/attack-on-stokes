import Spine.EdgeUpper

/-! A rational choice of q turns the two-mode upper bound into
two linear comparisons of trigonometric moments. -/

namespace SteklovOdd

private theorem pair_square {U q c k m : ℝ} (hq : 0 < q) (hm : 0 ≤ m)
    (hc : 8 * m ≤ (20 * U - 16 * c) * q) (hk : 8 * m * q ≤ 30 * U - 4 * k)
    (a b : ℝ) :
    c * (4 / 5 * a) ^ 2 + 2 * m * (4 / 5 * a) * (2 / 5 * b) + k * (2 / 5 * b) ^ 2 ≤
      U * (4 / 5 * a ^ 2 + 6 / 5 * b ^ 2) := by
  refine le_of_mul_le_mul_right ?_ hq
  have ha := mul_le_mul_of_nonneg_right hc (sq_nonneg a)
  have hb := mul_le_mul_of_nonneg_right hk (mul_nonneg hq.le (sq_nonneg b))
  have hs := mul_nonneg hm (sq_nonneg (a - q * b))
  linarith only [ha, hb, hs]

/-- The diagonal bounds are scaled by π. The nonnegative mixed term
is absorbed by the square of a − q b, without an eigenvalue computation. -/
theorem oddCosRecip_head_square {t U q : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hU : 0 < U) (hq : 0 < q)
    (hc : 8 * (Real.sin (Real.pi * t) + Real.sin (2 * (Real.pi * t)) / 2) ≤
      (20 * U - 16 * (Real.pi * t + Real.sin (Real.pi * t))) * q)
    (hk : 8 * (Real.sin (Real.pi * t) + Real.sin (2 * (Real.pi * t)) / 2) * q ≤
      30 * U - 4 * (Real.pi * t + Real.sin (3 * (Real.pi * t)) / 3)) :
    oddCosRecip t * Real.pi ≤ Real.pi / 5 + U := by
  have hm : 0 ≤ Real.sin (Real.pi * t) + Real.sin (2 * (Real.pi * t)) / 2 := by
    rw [Real.sin_two_mul]
    linarith only [(mixedCosine_bounds ht).1]
  have h : oddCosRecip t ≤ 1 / 5 + U / Real.pi := by
    apply oddCosRecip_of_head_bound ht (div_pos hU Real.pi_pos)
    intro a b
    rw [pairMass, ← mul_assoc (U / Real.pi), div_mul_cancel₀ _ Real.pi_pos.ne']
    exact pair_square hq hm hc hk a b
  have h' := mul_le_mul_of_nonneg_right h Real.pi_pos.le
  rw [add_mul, div_mul_cancel₀ _ Real.pi_pos.ne'] at h'
  linarith only [h']

end SteklovOdd
