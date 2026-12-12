import KTheta6N.Spine.P2Rates

/-!
Candidate finite comparison for the middle-prime rate. A uniform pointwise
comparison to any proposed profile transfers its weighted prime sum to the
actual normalizer sum, up to a constant times the prime logarithmic mass.
The definition and rate of an explicit profile and its comparison with
`Lmiddle` remain open. No Lean compiler has checked this file.
-/

namespace KTheta.P3MidRate

open Filter Finset
open scoped BigOperators
noncomputable section

/-- A proposed pointwise exponent, summed over exactly the actual middle band. -/
def weightedProfile (w : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ CustomPrimeSum.primeSupport n,
    if 108*p ≤ n then 0 else if p ≤ 3*n then w n p * Real.log (p : ℝ) else 0

/-- The full prime-log mass used to absorb a uniform pointwise error. -/
def primeMass (n : ℕ) : ℝ :=
  ∑ p ∈ CustomPrimeSum.primeSupport n, Real.log (p : ℝ)

/-- The finite mass is exactly the Chebyshev function at the support edge. -/
theorem primeMass_eq_theta (n : ℕ) :
    primeMass n = Chebyshev.theta (12 * (n : ℝ)) := by
  classical
  have hset : Finset.range (12*n+1) = Finset.Icc 0 (12*n) := by
    ext p
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  have hfloor : ⌊12 * (n : ℝ)⌋₊ = 12*n := by
    rw [show 12 * (n : ℝ) = (((12*n : ℕ) : ℝ)) by push_cast; ring]
    exact Nat.floor_natCast _
  unfold primeMass CustomPrimeSum.primeSupport
  rw [hset, Finset.sum_filter, Stage2High.theta_eq_sum_cPrime, hfloor]
  rfl

/-- This local hypothesis concerns the explicit finite exponent profile;
it is not a coefficientwise p-adic bound. -/
def ProfileComparison (w : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p ∈ CustomPrimeSum.primeSupport n,
    ¬ 108*p ≤ n → p ≤ 3*n →
      w n p - C ≤ (Normalization.Profile.L n p : ℝ)

theorem weightedProfile_lower (w : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (n : ℕ) (hlocal : ∀ p ∈ CustomPrimeSum.primeSupport n,
      ¬ 108*p ≤ n → p ≤ 3*n →
        w n p - C ≤ (Normalization.Profile.L n p : ℝ)) :
    weightedProfile w n - C * primeMass n ≤ CustomPrimeSum.middle n := by
  classical
  unfold weightedProfile primeMass CustomPrimeSum.middle
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
  have hcost : 0 ≤ C * Real.log (p : ℝ) := mul_nonneg hC hlog
  unfold CustomPrimeSum.middleTerm CustomPrimeSum.term
  by_cases hs : 108*p ≤ n
  · simp only [if_pos hs]
    linarith
  · by_cases hm : p ≤ 3*n
    · simp only [if_neg hs, if_pos hm]
      have hh := mul_le_mul_of_nonneg_right (hlocal p hp hs hm) hlog
      nlinarith
    · simp only [if_neg hs, if_neg hm]
      linarith

/-- The finite comparison and proposed profile rate imply the exact middle
rate; the PNT-based linear prime-mass bound is supplied by the audited high
band work. The two remaining claims are explicit. -/
theorem middle_rate_of_profile (w : ℕ → ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hprofile : RateLower (weightedProfile w) (-(86421/50000 : ℝ)))
    (hlocal : ProfileComparison w C) :
    RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ)) := by
  apply Middle.rateLower_of_linear_error _ _ _ (C*24) hprofile
  filter_upwards [hlocal, Stage3.High.theta_twelve_linear] with n hn hm
  have h := weightedProfile_lower w C hC n hn
  rw [← primeMass_eq_theta] at hm
  have hm' := mul_le_mul_of_nonneg_left hm hC
  nlinarith

end
end KTheta.P3MidRate
