import CollatzDeltaOne.PrimeTransfer.Prices.Power
import CollatzDeltaOne.PrimeTransfer.Prices.Radius
import CollatzDeltaOne.PrimeTransfer.Prices.Grid
import CollatzDeltaOne.PrimeTransfer.Prices.Certified

/-!
The price of an individual prefix family before the suffix is appended.
The factor 2^18959 splits into 2^(32*583) from the radius normalization
and 2^303 from the five bit budgets. A bid above the remaining number
of steps is allowed, as in the weighted last stage.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def radiusFactor : ℝ := radiusCore ^ (583/1000 : ℝ)
def decoderCost : ℝ := 2.850287 * 1.130935^32 / 0.02449
def ratioProduct : ℝ := 0.886136585 * 0.940464486 * 1.061335668 * 1.113922649 * 1.095152020

def fixedPrice : ℝ := 2^18959 * (decoderCost^5 * ratioProduct^33 * radiusFactor)
def askPrice (k j : ℕ) : ℝ := fixedPrice * (rate^(openingSteps - k + (j+1)))^33

theorem fixedPrice_pos : 0 < fixedPrice := by
  unfold fixedPrice decoderCost ratioProduct radiusFactor radiusCore
  positivity

theorem price_bound : fixedPrice * (rate^openingSteps)^33 ≤ prefixPrice := by
  have hr : 0 < radiusCore := by unfold radiusCore; positivity
  have hrad : radiusFactor^1000 ≤ radiusCore^583 := by
    unfold radiusFactor
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      show (583/1000:ℝ) * (↑(1000:ℕ) : ℝ) = ↑(583:ℕ) by norm_num, Real.rpow_natCast]
  have hp : 0 < rate := zero_lt_one.trans rate_gt
  have hc : 0 < decoderCost^5 * ratioProduct^33 := by unfold decoderCost ratioProduct; positivity
  have hx := radius_upper hrad
  unfold fixedPrice prefixPrice
  rw [mul_assoc, show (19432:ℕ) = 18959 + 473 by decide, pow_add, mul_left_comm (1.166209781:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hx hc.le)
    (pow_le_pow_left₀ (pow_pos hp openingSteps).le rate_power 33)
    (by positivity) (by positivity)).trans ?_
  norm_num [decoderCost, ratioProduct]

theorem offer_price {k n j : ℕ} (hk : k ≤ openingSteps) (hl : 1 ≤ k) (hj : j < n) :
    (discount rate k n j)^33 / prefixPrice ≤ 1 / askPrice k j := by
  have hr := zero_lt_one.trans rate_gt
  have ha : 0 < askPrice k j :=
    mul_pos fixedPrice_pos (pow_pos (pow_pos hr _) _)
  have he : discount rate k n j * rate^(openingSteps - k + (j+1)) = rate^openingSteps := by
    rw [discount, if_pos hj, mul_right_comm, ← pow_add,
      show k-1 + (openingSteps - k + (j+1)) = openingSteps+j by omega, pow_add,
      inv_pow, mul_assoc, mul_inv_cancel₀ (pow_pos hr j).ne', mul_one]
  rw [div_le_div_iff₀ (by unfold prefixPrice; positivity) ha, one_mul, askPrice,
    mul_left_comm, ← mul_pow, he]
  exact price_bound

#print axioms price_bound
#print axioms offer_price

end CollatzDeltaOne.PrimeTransfer.Prices
end
