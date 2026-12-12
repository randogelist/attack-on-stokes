import KTheta6N.Spine.P5Profile

/-!
Candidate one-digit factorial valuation and high-prime sigma reduction.
This file has not been compiled or axiom-audited. The conversion from
the finite quotient sum to clipped counts and the identification of the
scaffold with the seven-strip profile are still separate obligations.
-/

namespace KTheta.Phase6.Profile

open scoped BigOperators
open KTheta.Normalization.Profile
open KTheta.Phase5.Profile

noncomputable section

/-- If a prime square exceeds m, Legendre's factorial valuation has
only its first digit. This uses Mathlib's factorial-multiple identity
and the previously audited zero-valuation lemma. -/
theorem factorial_one_digit (p m : ℕ) [hp : Fact p.Prime]
    (hm : m < p^2) : padicValNat p (Nat.factorial m) = m / p := by
  have hp0 : 0 < p := hp.out.pos
  have hq : m / p < p := (Nat.div_lt_iff_lt_mul hp0).2 (by
    simpa only [pow_two] using hm)
  have hzInt : factorialValuation p (m / p) = 0 :=
    frozen_factorialValuation_eq_zero p (m / p) hp.out hq
  have hz : padicValNat p (Nat.factorial (m / p)) = 0 := by
    unfold factorialValuation at hzInt
    exact Int.ofNat.inj hzInt
  have hv := padicValNat_factorial_mul (p := p) (m / p)
  rw [padicValNat_mul_div_factorial] at hv
  simpa only [hz, zero_add] using hv

/-- In the high-prime band, the prime square exceeds all factorial
arguments appearing in the sigma reduction. -/
theorem high_prime_square_gt (n p : ℕ) (hn : 2 ≤ n) (hp : 3*n < p) :
    12*n < p^2 := by
  have hp0 : 0 < p := by omega
  have hmul := Nat.mul_lt_mul_of_pos_right hp hp0
  have hn2 : 2*n ≤ n*n := by nlinarith
  nlinarith

/-- A quotient below four counts its first three thresholds. This is
the pointwise finite-count step used before interchanging the sums. -/
theorem quotient_below_four (p t : ℕ) (hp : 0 < p) (ht : t < 4*p) :
    t / p = (if p ≤ t then 1 else 0) +
      (if 2*p ≤ t then 1 else 0) + (if 3*p ≤ t then 1 else 0) := by
  by_cases h1 : t < p
  · have hq : t / p = 0 := Nat.div_eq_of_lt h1
    simp [hq, show ¬ p ≤ t by omega, show ¬ 2*p ≤ t by omega,
      show ¬ 3*p ≤ t by omega]
  · by_cases h2 : t < 2*p
    · have hq : t / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      simp [hq, show p ≤ t by omega, show ¬ 2*p ≤ t by omega,
        show ¬ 3*p ≤ t by omega]
    · by_cases h3 : t < 3*p
      · have hq : t / p = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
        simp [hq, show p ≤ t by omega, show 2*p ≤ t by omega,
          show ¬ 3*p ≤ t by omega]
      · have hq : t / p = 3 := Nat.div_eq_of_lt_le (by omega) (by omega)
        simp [hq, show p ≤ t by omega, show 2*p ≤ t by omega,
          show 3*p ≤ t by omega]

/-- All factorial valuations in the exact high-band sigma expression
are their first quotients. The remaining sum is finite but has not yet
been converted into the closed clipped-count model. -/
theorem sigma_high_quotient_sum (n p : ℕ) (hn : 2 ≤ n)
    (hp : p.Prime) (hhigh : 3*n < p) :
    sigma n p = 12 * (n : ℤ) * (((8*n)/p : ℕ) : ℤ) -
      2 * ∑ j ∈ Finset.Ico 1 (6*n), (((2*j)/p : ℕ) : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hsq : 12*n < p^2 := high_prime_square_gt n p hn hhigh
  have h0 : factorialValuation p (8*n) = (((8*n)/p : ℕ) : ℤ) := by
    unfold factorialValuation
    exact congrArg Int.ofNat (factorial_one_digit p (8*n) (by omega))
  have hs : (∑ j ∈ Finset.Ico 1 (6*n), factorialValuation p (2*j)) =
      ∑ j ∈ Finset.Ico 1 (6*n), (((2*j)/p : ℕ) : ℤ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_Ico.mp hj).2
    unfold factorialValuation
    exact congrArg Int.ofNat (factorial_one_digit p (2*j) (by omega))
  rw [sigma_high_reduction n p hn hp hhigh, h0, hs]

end
end KTheta.Phase6.Profile
