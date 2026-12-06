import OddZetaConditional.Zeta7EulerCertificate
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic

/-!
# Prime cuts of the actual Euler numerator

For an odd prime p and p <= J < 2*p, the finite double sum defining
eulerNum J has exactly one potentially nonzero term modulo p. It occurs
at j = r = p-1. All other terms vanish by factorial-quotient or binomial
divisibility. This gives an explicit congruence for the actual numerator.

This is finite arithmetic, not a proof of cofinal nonzero rounded carries.
PREPARED_SOURCE: this extension has not yet been natively elaborated.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7PrimeCut

open Zeta7EulerCertificate

private theorem multiple_eq_of_lt_two_mul (p n : ℕ) (hn : 0 < n)
    (hdiv : p ∣ n) (hlt : n < 2 * p) : n = p := by
  obtain ⟨a, rfl⟩ := hdiv
  have ha0 : 0 < a := by
    by_contra h
    have ha : a = 0 := by omega
    simp only [ha, Nat.mul_zero, lt_self_iff_false] at hn
  have ha2 : a < 2 := by
    by_contra h
    have htwo : 2 ≤ a := by omega
    have hmul := Nat.mul_le_mul_left p htwo
    omega
  have ha : a = 1 := by omega
  simp only [ha, Nat.mul_one]

/-- Above the prime diagonal and below the next prime block, the
binomial coefficient at p-1 is divisible by p. -/
theorem prime_dvd_choose_predecessor (p j : ℕ) (hp : Nat.Prime p)
    (hpj : p ≤ j) (hj : j ≤ 2 * p - 2) :
    p ∣ Nat.choose j (p - 1) := by
  have hp2 := hp.two_le
  exact hp.dvd_choose (by omega) (by omega) hpj

/-- Removing any denominator r+1 other than p leaves the prime factor
in J!, throughout the interval p <= J < 2*p. -/
theorem prime_dvd_factorial_quotient (p J r : ℕ) (hp : Nat.Prime p)
    (hpJ : p ≤ J) (hJ : J < 2 * p) (hrJ : r + 1 ≤ J)
    (hrp : r + 1 ≠ p) : p ∣ J.factorial / (r + 1) := by
  have hrF : r + 1 ∣ J.factorial :=
    Nat.dvd_factorial (by omega) hrJ
  have hpF : p ∣ J.factorial := hp.dvd_factorial.mpr hpJ
  have hprod : p ∣ (J.factorial / (r + 1)) * (r + 1) := by
    rwa [Nat.div_mul_cancel hrF]
  rcases hp.dvd_mul.mp hprod with hquot | hden
  · exact hquot
  · exact (hrp (multiple_eq_of_lt_two_mul p (r + 1) (by omega)
      hden (by omega))).elim

theorem differenceNumerator_cast (p J j : ℕ) :
    (differenceNumerator J j : ZMod p) =
      (Finset.range (j + 1)).sum (fun r =>
        (-1 : ZMod p) ^ r * (Nat.choose j r : ZMod p) *
          ((J.factorial / (r + 1) : ℕ) : ZMod p) ^ 7) := by
  simp only [differenceNumerator, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]

/-- Every finite-difference numerator except the prime diagonal
vanishes modulo p. -/
theorem differenceNumerator_cast_eq_zero (p J j : ℕ) (hp : Nat.Prime p)
    (hpJ : p ≤ J) (hJ : J < 2 * p) (hj : j < J)
    (hjp : j ≠ p - 1) : (differenceNumerator J j : ZMod p) = 0 := by
  rw [differenceNumerator_cast]
  apply Finset.sum_eq_zero
  intro r hr
  have hrj := Finset.mem_range.mp hr
  have hrJ : r + 1 ≤ J := by omega
  by_cases hrp : r + 1 = p
  · have hre : r = p - 1 := by omega
    have hchoose : (Nat.choose j r : ZMod p) = 0 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      rw [hre]
      exact prime_dvd_choose_predecessor p j hp (by omega) (by omega)
    simp only [hchoose, mul_zero, zero_mul]
  · have hquot : ((J.factorial / (r + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr
        (prime_dvd_factorial_quotient p J r hp hpJ hJ hrJ hrp)
    simp only [hquot, zero_pow (by norm_num : (7 : ℕ) ≠ 0), mul_zero]

/-- At j=p-1 the unique surviving summand has positive sign. -/
theorem differenceNumerator_prime_predecessor (p J : ℕ) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hpJ : p ≤ J) (hJ : J < 2 * p) :
    (differenceNumerator J (p - 1) : ZMod p) =
      ((J.factorial / p : ℕ) : ZMod p) ^ 7 := by
  have hp1 : 1 ≤ p := by omega
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp1
  have hsign : (-1 : ZMod p) ^ (p - 1) = 1 := by
    obtain ⟨a, ha⟩ := hp.even_sub_one (by omega)
    have hea : p - 1 = 2 * a := by omega
    rw [hea, pow_mul]
    norm_num
  rw [differenceNumerator_cast]
  calc
    _ = (-1 : ZMod p) ^ (p - 1) * (Nat.choose (p - 1) (p - 1) : ZMod p) *
        ((J.factorial / (p - 1 + 1) : ℕ) : ZMod p) ^ 7 := by
      apply Finset.sum_eq_single (p - 1)
      · intro r hr hrne
        have hrj := Finset.mem_range.mp hr
        have hrJ : r + 1 ≤ J := by omega
        have hrp : r + 1 ≠ p := by omega
        have hquot : ((J.factorial / (r + 1) : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr
            (prime_dvd_factorial_quotient p J r hp hpJ hJ hrJ hrp)
        simp only [hquot, zero_pow (by norm_num : (7 : ℕ) ≠ 0), mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    _ = ((J.factorial / p : ℕ) : ZMod p) ^ 7 := by
      simp only [hsign, Nat.choose_self, Nat.cast_one, he, one_mul]

/-- Explicit prime-cut residue of the actual Euler numerator. -/
theorem eulerNum_prime_cut_cast (p J : ℕ) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hpJ : p ≤ J) (hJ : J < 2 * p) :
    (eulerNum J : ZMod p) =
      (64 : ZMod p) * (2 : ZMod p) ^ (J - p) *
        ((J.factorial / p : ℕ) : ZMod p) ^ 7 := by
  have hp1 : 1 ≤ p := by omega
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp1
  have hsum :
      (Finset.range J).sum (fun j =>
        (2 : ZMod p) ^ (J - (j + 1)) * (differenceNumerator J j : ZMod p)) =
      (2 : ZMod p) ^ (J - p) * ((J.factorial / p : ℕ) : ZMod p) ^ 7 := by
    calc
      _ = (2 : ZMod p) ^ (J - (p - 1 + 1)) *
          (differenceNumerator J (p - 1) : ZMod p) := by
        apply Finset.sum_eq_single (p - 1)
        · intro j hj hjne
          rw [differenceNumerator_cast_eq_zero p J j hp hpJ hJ
            (Finset.mem_range.mp hj) hjne, mul_zero]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr (by omega))).elim
      _ = (2 : ZMod p) ^ (J - p) * ((J.factorial / p : ℕ) : ZMod p) ^ 7 := by
        rw [he, differenceNumerator_prime_predecessor p J hp hp3 hpJ hJ]
  have hcast : (eulerNum J : ZMod p) =
      (64 : ZMod p) * (Finset.range J).sum (fun j =>
        (2 : ZMod p) ^ (J - (j + 1)) * (differenceNumerator J j : ZMod p)) := by
    simp only [eulerNum, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow]
  rw [hcast, hsum]
  ring

/-- The same finite arithmetic identity as an integer congruence. -/
theorem eulerNum_prime_cut_modEq (p J : ℕ) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hpJ : p ≤ J) (hJ : J < 2 * p) :
    eulerNum J ≡
      64 * (2 : ℤ) ^ (J - p) * ((J.factorial / p : ℕ) : ℤ) ^ 7
        [ZMOD (p : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast] using
    eulerNum_prime_cut_cast p J hp hp3 hpJ hJ

end AttackOnZeta.Zeta7PrimeCut
