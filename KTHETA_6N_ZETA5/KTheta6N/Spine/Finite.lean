import KTheta6N.Spine.KThetaNormalizerProfile
import KTheta6N.Spine.HighPrime
import KTheta6N.Spine.Criterion

/-! The signed profile, including the original six-unit zero-class loss.
These lemmas do not assert coefficientwise valuations for the determinant. -/

namespace KTheta6N
open KTheta KTheta.Normalization Polynomial

theorem highOffset_profile (n p : ℕ) :
    highOffset n p = Profile.highRaw n p := by
  rw [highOffset_eq]
  rfl

theorem L_eq_compact_high {n p : ℕ} (hn : Profile.localThreshold ≤ n)
    (hp : 3 * n < p) (h12 : p ≤ 12 * n) :
    Profile.L n p = Profile.sigma n p + highOffset n p := by
  have hs : ¬108 * p ≤ n := by omega
  rw [Profile.L, if_neg (not_lt.mpr hn), if_neg hs, if_neg (not_le.mpr hp),
    if_pos h12, Profile.Lhigh, highOffset_profile]

/-- Specialize the generic theorem before Lean tries to infer the prime
set and exponent function from the value of the rational product. -/
theorem normalized_lift_iff (n : ℕ) :
    (∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) =
      C (Profile.multiplier n) * Family.F n) ↔
    LocalBounds (Family.F n) (Finset.range (12 * n + 1)) (Profile.L n) := by
  unfold Profile.multiplier compactNormalizer
  exact integral_normalizer_iff (Family.F n) (Finset.range (12 * n + 1)) (Profile.L n)

theorem multiplier_positive (n : ℕ) : 0 < Profile.multiplier n :=
  compactNormalizer_pos Profile.L n

theorem multiplier_log (n : ℕ) :
    Real.log (Profile.multiplier n : ℝ) =
      -(∑ p ∈ (Finset.range (12 * n + 1)).filter Nat.Prime,
        (Profile.L n p : ℝ) * Real.log (p : ℝ)) :=
  log_compactNormalizer Profile.L n

end KTheta6N

#print axioms KTheta6N.integer_scaled_eval₂
#print axioms KTheta6N.irrational_of_small_integer_polynomials
#print axioms KTheta6N.normalized_lift_iff
#print axioms KTheta6N.L_eq_compact_high
#print axioms KTheta6N.multiplier_positive
#print axioms KTheta6N.multiplier_log
