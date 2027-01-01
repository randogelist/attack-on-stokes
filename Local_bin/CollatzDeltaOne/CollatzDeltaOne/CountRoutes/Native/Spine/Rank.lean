import CollatzDeltaOne.CountRoutes.Spine.CountBridge
import CollatzDeltaOne.PrimeTransfer.Prices.RefinedDensity

/-! The project count stops just before n+1. Both estimates below refer
to that single ordinary density. Keep the two large powers symbolic. -/
namespace CollatzDeltaOne.CountRoutes.Native
open Filter Topology
open CollatzDeltaOne.Positive.Windows
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

theorem rank_value : ChainBound.rank = 540000000046475800159 := by
  decide +kernel

/-- Bounding the two logarithms separately beats the one-step estimate. -/
private theorem drift_estimate :
    16 * CollatzDeltaOne.drift < (2544000 : ℝ) / 1000000 := by
  have ha := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8/7)
  have hb := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/6)
  have he : Real.log ((4:ℝ)/3) = Real.log (8/7) + Real.log (7/6) := by
    rw [← Real.log_mul (by norm_num : (8:ℝ)/7 ≠ 0) (by norm_num : (7:ℝ)/6 ≠ 0)]
    exact congrArg Real.log (show (4:ℝ)/3 = 8/7 * (7/6) by norm_num)
  unfold CollatzDeltaOne.drift
  rw [he]
  linarith only [ha, hb]

theorem factor {x : ℝ} (hx : 0 < x) :
    1 / x < (2544000 : ℝ) / 1000000 * (1 / (16*x) / CollatzDeltaOne.drift) := by
  rw [div_div, ← mul_div_assoc, mul_one]
  have h : 0 < 16*x*CollatzDeltaOne.drift :=
    mul_pos (mul_pos (by norm_num) hx) CollatzDeltaOne.drift_pos
  apply (div_lt_div_iff₀ hx h).mpr
  rw [one_mul, mul_right_comm (16:ℝ) x CollatzDeltaOne.drift]
  exact mul_lt_mul_of_pos_right drift_estimate hx

theorem dyadic_lt_chain :
    (1:ℝ) / 2^(2 * 3^540000000046475800158 : ℕ) < ChainBound.bound := by
  unfold ChainBound.bound CollatzDeltaOne.Positive.floorAt
  rw [rank_value, show (540000000046475800159:ℕ) - 1 = 540000000046475800158 by decide]
  exact factor (pow_pos (by norm_num : (0:ℝ) < 2) _)

theorem refined {δ : ℝ} (hd : HasDensity δ) :
    ShortPaths.bound < ChainBound.bound ∧ ChainBound.bound ≤ δ ∧
    (1:ℝ) / 2^(2 * 3^540000000046475800158 : ℕ) < δ ∧
    (1:ℝ) / 10^((10:ℕ)^257645490915111066972) < δ := by
  have hs := Project.share_iff.mp hd
  have hl := ChainBound.lower hs
  obtain ⟨d, hc, _, ht⟩ := ChainBound.natural_density
  have ht' : Tendsto CollatzDeltaOne.share atTop (𝓝 d) := ht
  have he : d = δ := tendsto_nhds_unique ht' hs
  exact ⟨ChainBound.gain, hl, dyadic_lt_chain.trans_le hl, hc.trans_eq he⟩

end CollatzDeltaOne.CountRoutes.Native
