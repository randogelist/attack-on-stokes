import KTheta6N.Spine.RateLocalCompare

/-!
# Middle prime sum at the stronger rate

The actual exponent comparison costs at most 26002590 times the prime
logarithmic mass. Its linear growth causes no loss in the quadratic rate.
The sampled limit and the interpretation of the rational cells remain
explicit hypotheses in the last theorem.
-/

open Filter Topology KTheta

namespace KTheta6N

/-- Transfer a lower rate at any level from the sampled model to the actual
middle sum. The frozen comparison and the linear prime-mass bound are used
at the same index. -/
theorem middleRate_of_weightedProfile {L : ℝ}
    (hmodel : RateLower (P3MidRate.weightedProfile Advance.Rate.sampledProfile) L) :
    RateLower CustomPrimeSum.middle L := by
  apply KTheta.Middle.rateLower_of_linear_error _ _ _ (26002590 * 24) hmodel
  filter_upwards [RateFirst.sampled_profile_comparison, Stage3.High.theta_twelve_linear]
    with n hn hm
  have hcmp := P3MidRate.weightedProfile_lower Advance.Rate.sampledProfile
    26002590 (by norm_num) n hn
  rw [← P3MidRate.primeMass_eq_theta] at hm
  have hcost : (26002590 : ℝ) * P3MidRate.primeMass n ≤
      (26002590 * 24) * (n : ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (by norm_num)
  linarith only [hcmp, hcost]

/-- A lower bound for any limit of the scaled model is a lower rate for the
actual middle sum, with no rounding of that bound. -/
theorem middleRate_of_limit {R L : ℝ}
    (hlimit : Tendsto Advance.Rate.scaledWeightedProfile atTop (𝓝 R))
    (hL : L ≤ R) :
    RateLower CustomPrimeSum.middle L := by
  apply middleRate_of_weightedProfile
  intro ε hε
  have hlt : L - ε < R := (sub_lt_self _ hε).trans_le hL
  have hevent := (tendsto_order.1 hlimit).1 _ hlt
  filter_upwards [hevent, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  change L - ε < P3MidRate.weightedProfile Advance.Rate.sampledProfile n /
    (n : ℝ)^2 at hn
  exact ((lt_div_iff₀ (sq_pos_of_pos hnpos)).mp hn).le

/-- The rational certificate yields the stronger target once its link to
the profile integral and the sampled prime-sum limit are supplied. -/
theorem middleRate
    (hlimit : Tendsto Advance.Rate.scaledWeightedProfile atTop
      (𝓝 NextProof.Rate.profileRate))
    (hsemantic : (NextThree.Rate.pieceTotal : ℝ) ≤ NextProof.Rate.profileRate) :
    RateLower CustomPrimeSum.middle (-(1727/1000 : ℝ)) := by
  apply middleRate_of_limit hlimit
  calc
    -(1727/1000 : ℝ) ≤ (-(1726166494686 : ℝ)) / (10^12 : ℝ) := by norm_num
    _ ≤ (NextThree.Rate.pieceTotal : ℝ) := NextThree.Rate.certified_piece_total_lower_real
    _ ≤ NextProof.Rate.profileRate := hsemantic

end KTheta6N
