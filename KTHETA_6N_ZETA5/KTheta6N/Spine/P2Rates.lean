import KTheta6N.Spine.NextPrime
import KTheta6N.Spine.KThetaStage3High

/-!
A candidate reduction of the high-band prime-rate input.  The imported
Stage3High module gives the seven-strip PNT rate and a linear bound for theta;
that source module and this bridge still require a Lean build and axiom audit.

The only new mathematical premise is an eventual *pointwise* comparison of
this explicit affine profile with the actual signed normalizer exponent, up to
one constant independent of n and p.  No such comparison is asserted here.
-/
namespace KTheta.Phase2.Rates

open Filter Finset
open scoped BigOperators
noncomputable section

/-- The exact finite discrepancy still to be proved, on the high prime window.
The constant is uniform in both n and p. -/
def HighProfileComparison (C : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p ∈ Stage3.High.window n, p.Prime →
    Stage3.High.profileWeight n p - C ≤ (Normalization.Profile.L n p : ℝ)

/-- Rewrite the actual high band as a sum over the half-open high window. -/
theorem high_eq_window (n : ℕ) :
    CustomPrimeSum.high n =
      ∑ p ∈ Stage3.High.window n,
        (if p.Prime then CustomPrimeSum.term n p else 0) := by
  have hset : (CustomPrimeSum.primeSupport n).filter (fun p => 3*n < p) =
      (Stage3.High.window n).filter Nat.Prime := by
    ext p
    simp only [CustomPrimeSum.primeSupport, Stage3.High.window, Finset.mem_filter,
      Finset.mem_range, Finset.mem_Ioc]
    by_cases hp : Nat.Prime p <;>
      simp only [hp, and_true, true_and, and_false, false_and, iff_self] <;> omega
  have hterm : ∀ p ∈ CustomPrimeSum.primeSupport n,
      CustomPrimeSum.highTerm n p =
        if 3*n < p then CustomPrimeSum.term n p else 0 := by
    intro p hp
    unfold CustomPrimeSum.highTerm
    by_cases hh : 3*n < p
    · have hs : ¬ 108*p ≤ n := by omega
      have hm : ¬ p ≤ 3*n := by omega
      simp [hh, hs, hm]
    · have hm : p ≤ 3*n := by omega
      by_cases hs : 108*p ≤ n <;> simp [hh, hs, hm]
  calc
    CustomPrimeSum.high n =
        ∑ p ∈ CustomPrimeSum.primeSupport n,
          (if 3*n < p then CustomPrimeSum.term n p else 0) := by
      unfold CustomPrimeSum.high
      exact Finset.sum_congr rfl hterm
    _ = ∑ p ∈ (CustomPrimeSum.primeSupport n).filter (fun p => 3*n < p),
          CustomPrimeSum.term n p := by rw [Finset.sum_filter]
    _ = ∑ p ∈ (Stage3.High.window n).filter Nat.Prime,
          CustomPrimeSum.term n p := by rw [hset]
    _ = ∑ p ∈ Stage3.High.window n,
          (if p.Prime then CustomPrimeSum.term n p else 0) := by
      rw [Finset.sum_filter]

/-- A fixed pointwise discrepancy costs at most C theta(12n) in the sum. -/
theorem high_aggregate_of_comparison (n : ℕ) (hn : n ≠ 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ p ∈ Stage3.High.window n, p.Prime →
      Stage3.High.profileWeight n p - C ≤ (Normalization.Profile.L n p : ℝ)) :
    Stage2High.stripListAverage KTheta.High.pieces (n : ℝ) * (n : ℝ)^2 -
      C * Chebyshev.theta (12 * (n : ℝ)) ≤ CustomPrimeSum.high n := by
  have hsum : (∑ p ∈ Stage3.High.window n,
      (if p.Prime then Stage3.High.profileWeight n p - C else 0) * Real.log (p : ℝ)) ≤
      CustomPrimeSum.high n := by
    rw [high_eq_window]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hprime : p.Prime
    · simp only [if_pos hprime, CustomPrimeSum.term]
      exact mul_le_mul_of_nonneg_right (hc p hp hprime)
        (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
    · simp [hprime]
  have hid : (∑ p ∈ Stage3.High.window n,
      (if p.Prime then Stage3.High.profileWeight n p - C else 0) * Real.log (p : ℝ)) =
      Stage2High.stripListAverage KTheta.High.pieces (n : ℝ) * (n : ℝ)^2 -
        C * (Chebyshev.theta (12 * (n : ℝ)) - Chebyshev.theta (3 * (n : ℝ))) := by
    have hp : ∀ p : ℕ,
        (if p.Prime then Stage3.High.profileWeight n p - C else 0) * Real.log (p : ℝ) =
          Stage3.High.profileWeight n p * Stage2High.cPrime p - C * Stage2High.cPrime p := by
      intro p
      by_cases hpp : p.Prime <;> simp [Stage2High.cPrime, hpp] <;> ring
    have ht : (∑ p ∈ Stage3.High.window n, Stage2High.cPrime p) =
        Chebyshev.theta (12 * (n : ℝ)) - Chebyshev.theta (3 * (n : ℝ)) := by
      have hab : (((3*n : ℕ) : ℝ)) ≤ (((12*n : ℕ) : ℝ)) := by
        exact_mod_cast (show 3*n ≤ 12*n by omega)
      have htheta := Stage3.High.theta_difference
        (((3*n : ℕ) : ℝ)) (((12*n : ℕ) : ℝ)) hab
      simp only [Nat.floor_natCast] at htheta
      simpa only [Stage3.High.window, Nat.cast_mul, Nat.cast_ofNat] using htheta.symm
    simp_rw [hp]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Stage3.High.profile_sum_eq n hn, ht]
  rw [hid] at hsum
  have htheta := mul_nonneg hC (Stage3.High.theta_nonneg (3 * (n : ℝ)))
  linarith

/-- Seven-strip PNT plus the displayed finite comparison gives the exact high
rate required by `irrational_actual_of_eight_inputs`. -/
theorem high_rate_of_profile_comparison (C : ℝ) (hC : 0 ≤ C)
    (hc : HighProfileComparison C) :
    RateLower CustomPrimeSum.high (-(145/4 : ℝ)) := by
  apply KTheta.Middle.rateLower_of_linear_error _ _ _ (24*C) Stage3.High.profile_rate
  filter_upwards [hc, Stage3.High.theta_twelve_linear, eventually_ge_atTop (1:ℕ)]
    with n hn ht hn1
  have hn0 : n ≠ 0 := by omega
  have hb := high_aggregate_of_comparison n hn0 C hC hn
  have he := mul_le_mul_of_nonneg_left ht hC
  nlinarith

/-- Conditional root with the high-rate hypothesis reduced to the pointwise
finite profile comparison. All seven other inputs remain explicit. -/
theorem irrational_of_high_profile_comparison
    (hsmall : CustomSmall.FrozenSmallCoefficientBound)
    (hmiddle : CustomChain.MiddleCoefficients)
    (hhigh : CustomChain.HighCoefficients)
    (htail : CustomChain.TailCoefficients)
    (M I : ℝ)
    (hcap : CustomChain.Arch.FrozenPotentialCap M I)
    (hconfig : CustomChain.Arch.FrozenConfigurationBound M I)
    (hmiddleRate : RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ)))
    (C : ℝ) (hC : 0 ≤ C) (hc : HighProfileComparison C) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  CustomChain.NextPrime.irrational_actual_of_eight_inputs hsmall hmiddle hhigh htail
    M I hcap hconfig hmiddleRate (high_rate_of_profile_comparison C hC hc)

end
end KTheta.Phase2.Rates
