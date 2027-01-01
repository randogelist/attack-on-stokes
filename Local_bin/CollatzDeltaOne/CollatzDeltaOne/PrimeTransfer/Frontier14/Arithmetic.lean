import CollatzDeltaOne.PrimeTransfer.Prices.Endpoint

/-! Numerical specialization for the shorter suffix and the new visit rate. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

def sourceYield : ℝ := 0.00193755504928470
def priceCap : ℝ := 1.151463597220 * 2^19412
def routeCost : ℝ := 2^(753+16961) * priceCap
def visitRate : ℝ := 0.956306861320
def receiverFloor : ℝ := 0.164946731628 / 2^36291
def floor14 : ℝ := 1.2137081072 / 2^36359

theorem cost_pos : 0 < routeCost := by unfold routeCost priceCap; positivity
theorem visit_pos : 0 < visitRate := by unfold visitRate; norm_num

/-- Cancel the large common power before certifying the price. -/
theorem mass_arithmetic : receiverFloor < sourceYield * 3^531 / routeCost := by
  have hc : routeCost = 2^36291 * (1.151463597220 * 2^835) := by
    unfold routeCost priceCap
    rw [mul_left_comm ((2:ℝ)^(753+16961)), ← pow_add,
        mul_left_comm ((2:ℝ)^36291), ← pow_add]
  rw [lt_div_iff₀ cost_pos, hc, receiverFloor, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity : (2:ℝ)^36291 ≠ 0)]
  norm_num [sourceYield]

private theorem visit_scaled (z : ℝ) (hz : 0 < z) :
    1.2137081072 / (z * 2^68) / 2 * Prices.width <
      visitRate * (0.164946731628 / z) / (3*2^65) := by
  unfold Prices.width visitRate
  field_simp <;> norm_num

/-- Analytic width and normalization in Prices.of_window. -/
theorem visit_arithmetic :
    floor14 / 2 * Prices.width < visitRate * receiverFloor / (3*2^65) := by
  unfold floor14 receiverFloor
  rw [show (2:ℝ)^36359 = 2^36291 * 2^68 from pow_add 2 36291 68]
  exact visit_scaled _ (by positivity)

theorem normalized :
    floor14 / 2 * Prices.width <
      visitRate * (sourceYield * 3^531 / routeCost) / (3*2^65) :=
  visit_arithmetic.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left mass_arithmetic.le visit_pos.le) (by positivity))

end CollatzDeltaOne.PrimeTransfer.Frontier14
end
