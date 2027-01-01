import Mathlib

/-! Delayed lower bounds for the unrestricted forecast with weight one. -/
namespace CollatzDeltaOne.StrongestBound

/-- One step with the common comparison ratio r. Apply the raw bound
to the previous three totals or to the three initial allowances.
The floor inequality includes all rounding losses. -/
theorem forecast_step {r X X' B Y Y' Z e f : ℝ} (hr : 1 ≤ r)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hX : r * Y ≤ X)
    (hB : B ≤ r * Z) (hZ : 0 ≤ Z)
    (hcost : X - X' ≤ e * Real.sqrt B + f)
    (hfloor : Y' ≤ Y - e * Real.sqrt Z - f) :
    r * Y' ≤ X' := by
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  have hsq : B ≤ (r * Real.sqrt Z)^2 := by
    rw [mul_pow, Real.sq_sqrt hZ, pow_two]
    exact hB.trans (mul_le_mul_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left hr hr0) hZ)
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (mul_nonneg hr0 (Real.sqrt_nonneg Z))] at hroot
  have h1 := mul_le_mul_of_nonneg_left hroot he
  have h2 : f ≤ r * f := by simpa using mul_le_mul_of_nonneg_right hr hf
  have h3 := mul_le_mul_of_nonneg_left hfloor hr0
  linear_combination h3 + h1 + h2 + hcost + hX

/-- The full reset charge is increasing in the unknown initial total. -/
theorem reset_bound {A C : ℝ} (h : A ≤ C) :
    A - 21 * (0.30*A + 0.026411)/211308591 ≤
    C - 21 * (0.30*C + 0.026411)/211308591 := by
  linarith only [h]

/-- Comparison of the last mass with the starting one after any
finite number of late steps, before passing to the projection limit. -/
theorem debit_telescope (m fee : ℕ → ℝ)
    (h : ∀ i, m i - m (i+1) ≤ fee i) (j : ℕ) :
    m 0 - (∑ i ∈ Finset.range j, fee i) ≤ m j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, h j]

end CollatzDeltaOne.StrongestBound
