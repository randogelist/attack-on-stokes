import PrimeSeedPrimality
import Mathlib.FieldTheory.Finite.Basic

/-!
# A larger admissible prime from one prime seed

Prepared for Lean 4.33.0 and mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d.

STATUS: STATIC SOURCE CANDIDATE. No Lean compilation or kernel audit has
been performed for this file. No native work-pass or final certification
is claimed.

The generic development has no project axioms. PrimeSeedPrimality proves
the selected integer prime without a task-specific axiom. This module
introduces exactly one task-specific axiom, RECORD_SEED_IS_PRIME, for
the stronger exact-order, progression and growth results.

The selected successor is Nat.minFac (2^p - 1). Its definition remains
symbolic. This file does not evaluate that factor, does not certify
2^p - 1 itself as prime, and does not establish a new numerical prime record.
-/

namespace PrimeSeedAdmissibility

/-- The exact arithmetic meaning of "admissible" in this module. -/
structure Admissible (p q : ℕ) : Prop where
  prime : Nat.Prime q
  divides : q ∣ mersenne p
  order_eq : orderOf (2 : ZMod q) = p
  progression : 2 * p ∣ q - 1
  lower_bound : 2 * p + 1 ≤ q
  upper_bound : q ≤ mersenne p

/-- A prime factor of a prime-exponent Mersenne number has exact order `p`
for the residue of `2`, and hence `p` divides the predecessor of the factor. -/
theorem prime_factor_order_and_pred_dvd
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hdiv : q ∣ mersenne p) :
    orderOf (2 : ZMod q) = p ∧ p ∣ q - 1 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  have hcast : ((mersenne p : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff (mersenne p) q).mpr hdiv
  have hpow : (2 : ZMod q) ^ p = 1 := by
    calc
      (2 : ZMod q) ^ p = ((2 ^ p : ℕ) : ZMod q) := by simp
      _ = ((mersenne p + 1 : ℕ) : ZMod q) :=
        congrArg (fun n : ℕ => (n : ZMod q)) (succ_mersenne p).symm
      _ = ((mersenne p : ℕ) : ZMod q) + 1 := by
        simp only [Nat.cast_add, Nat.cast_one]
      _ = 1 := by rw [hcast, zero_add]
  have htwo_ne_zero : (2 : ZMod q) ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have htwo_ne_one : (2 : ZMod q) ≠ 1 := by
    intro hone
    have hcancel : (1 : ZMod q) + 1 = (1 : ZMod q) + 0 := by
      simpa only [one_add_one_eq_two, add_zero] using hone
    exact one_ne_zero (add_left_cancel hcancel)
  have horder : orderOf (2 : ZMod q) = p :=
    orderOf_eq_prime hpow htwo_ne_one
  refine ⟨horder, ?_⟩
  simpa only [horder] using ZMod.orderOf_dvd_card_sub_one htwo_ne_zero

/-- Every prime factor is larger than the prime exponent, including `p = 2`. -/
theorem prime_factor_gt
    {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hdiv : q ∣ mersenne p) : p < q := by
  have hpred := (prime_factor_order_and_pred_dvd hp hq hdiv).2
  have hq_two : 2 ≤ q := hq.two_le
  have hpred_pos : 0 < q - 1 := by omega
  have hle : p ≤ q - 1 := Nat.le_of_dvd hpred_pos hpred
  omega

/-- Odd prime exponents force prime divisors into the progression `1 mod 2*p`. -/
theorem prime_factor_two_mul_dvd
    {p q : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p)
    (hq : Nat.Prime q) (hdiv : q ∣ mersenne p) : 2 * p ∣ q - 1 := by
  have hgt : p < q := prime_factor_gt hp hq hdiv
  have hq_ne_two : q ≠ 2 := by omega
  have htwo_dvd : 2 ∣ q - 1 := (hq.even_sub_one hq_ne_two).two_dvd
  have hp_dvd : p ∣ q - 1 := (prime_factor_order_and_pred_dvd hp hq hdiv).2
  exact Nat.Prime.dvd_mul_of_dvd_ne (by omega : 2 ≠ p)
    Nat.prime_two hp htwo_dvd hp_dvd

/-- Quantitative lower bound for every prime divisor. -/
theorem prime_factor_lower_bound
    {p q : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p)
    (hq : Nat.Prime q) (hdiv : q ∣ mersenne p) : 2 * p + 1 ≤ q := by
  have hmul_dvd : 2 * p ∣ q - 1 :=
    prime_factor_two_mul_dvd hp hp_three hq hdiv
  have hq_two : 2 ≤ q := hq.two_le
  have hpred_pos : 0 < q - 1 := by omega
  have hle : 2 * p ≤ q - 1 := Nat.le_of_dvd hpred_pos hmul_dvd
  omega

theorem primeStep_prime {p : ℕ} (hp : Nat.Prime p) :
    Nat.Prime (primeStep p) :=
  primeStep_prime_of_one_lt hp.one_lt

theorem primeStep_gt {p : ℕ} (hp : Nat.Prime p) : p < primeStep p :=
  prime_factor_gt hp (primeStep_prime hp) (primeStep_dvd p)

/-- Generic endpoint: ordinary hypotheses, with no task-specific axiom. -/
theorem MERSENNE_SEED_CANONICAL_PRIME_SUCCESSOR
    {p : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p) :
    Admissible p (primeStep p) := by
  have hq : Nat.Prime (primeStep p) := primeStep_prime hp
  have hdiv : primeStep p ∣ mersenne p := primeStep_dvd p
  have hpos : 0 < mersenne p :=
    lt_trans Nat.zero_lt_one (one_lt_mersenne.mpr hp.one_lt)
  exact {
    prime := hq
    divides := hdiv
    order_eq := (prime_factor_order_and_pred_dvd hp hq hdiv).1
    progression := prime_factor_two_mul_dvd hp hp_three hq hdiv
    lower_bound := prime_factor_lower_bound hp hp_three hq hdiv
    upper_bound := Nat.le_of_dvd hpos hdiv
  }

/-- A supplied nontrivial divisor below the square of the factor bound
is prime. Its divisibility is an explicit proof argument, not an axiom. -/
theorem small_mersenne_divisor_prime
    {p d : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p)
    (hd_one : 1 < d) (hd_small : d < (2 * p + 1) ^ 2)
    (hd_div : d ∣ mersenne p) : Nat.Prime d := by
  by_contra hd_composite
  have hq_prime : Nat.Prime (Nat.minFac d) :=
    Nat.minFac_prime (ne_of_gt hd_one)
  have hq_div : Nat.minFac d ∣ mersenne p :=
    (Nat.minFac_dvd d).trans hd_div
  have hq_lower : 2 * p + 1 ≤ Nat.minFac d :=
    prime_factor_lower_bound hp hp_three hq_prime hq_div
  have hsq_lower : (2 * p + 1) ^ 2 ≤ Nat.minFac d ^ 2 := by
    simpa only [sq] using Nat.mul_le_mul hq_lower hq_lower
  have hd_pos : 0 < d := lt_trans Nat.zero_lt_one hd_one
  have hsq_upper : Nat.minFac d ^ 2 ≤ d :=
    Nat.minFac_sq_le_self hd_pos hd_composite
  exact (not_le_of_gt hd_small) (hsq_lower.trans hsq_upper)

theorem small_mersenne_divisor_admissible
    {p d : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p)
    (hd_one : 1 < d) (hd_small : d < (2 * p + 1) ^ 2)
    (hd_div : d ∣ mersenne p) : Admissible p d := by
  have hd_prime : Nat.Prime d :=
    small_mersenne_divisor_prime hp hp_three hd_one hd_small hd_div
  have hpos : 0 < mersenne p :=
    lt_trans Nat.zero_lt_one (one_lt_mersenne.mpr hp.one_lt)
  exact {
    prime := hd_prime
    divides := hd_div
    order_eq := (prime_factor_order_and_pred_dvd hp hd_prime hd_div).1
    progression := prime_factor_two_mul_dvd hp hp_three hd_prime hd_div
    lower_bound := prime_factor_lower_bound hp hp_three hd_prime hd_div
    upper_bound := Nat.le_of_dvd hpos hd_div
  }

/-- Iterate canonical factor selection; no claim of efficient evaluation. -/
def primeChain (p : ℕ) : ℕ → ℕ
  | 0 => p
  | n + 1 => primeStep (primeChain p n)

theorem primeChain_invariant
    {p : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p) (n : ℕ) :
    Nat.Prime (primeChain p n) ∧ 3 ≤ primeChain p n := by
  induction n with
  | zero => exact ⟨hp, hp_three⟩
  | succ n ih =>
    change Nat.Prime (primeStep (primeChain p n)) ∧
      3 ≤ primeStep (primeChain p n)
    exact ⟨primeStep_prime ih.1,
      le_trans ih.2 (Nat.le_of_lt (primeStep_gt ih.1))⟩

theorem primeChain_admissible
    {p : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p) (n : ℕ) :
    Admissible (primeChain p n) (primeChain p (n + 1)) := by
  change Admissible (primeChain p n) (primeStep (primeChain p n))
  exact MERSENNE_SEED_CANONICAL_PRIME_SUCCESSOR
    (primeChain_invariant hp hp_three n).1
    (primeChain_invariant hp hp_three n).2

theorem primeChain_step_gt
    {p : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p) (n : ℕ) :
    primeChain p n < primeChain p (n + 1) := by
  exact primeStep_gt (primeChain_invariant hp hp_three n).1

/-- An exponential lower bound stated without truncated subtraction. -/
theorem primeChain_growth
    {p : ℕ} (hp : Nat.Prime p) (hp_three : 3 ≤ p) (n : ℕ) :
    2 ^ n * (p + 1) ≤ primeChain p n + 1 := by
  induction n with
  | zero => simp [primeChain]
  | succ n ih =>
    have hstep : 2 * primeChain p n + 1 ≤ primeChain p (n + 1) :=
      (primeChain_admissible hp hp_three n).lower_bound
    calc
      2 ^ (n + 1) * (p + 1) = 2 * (2 ^ n * (p + 1)) := by
        rw [pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
      _ ≤ 2 * (primeChain p n + 1) := Nat.mul_le_mul_left 2 ih
      _ ≤ primeChain p (n + 1) + 1 := by omega

/-! ## Fixed record seed and the single requested external axiom -/

/-- The conditional theorem remains usable with an explicit input proof. -/
theorem record_seed_admissible_of_prime
    (hprime : Nat.Prime recordSeed) : Admissible recordSeed recordSuccessor :=
  MERSENNE_SEED_CANONICAL_PRIME_SUCCESSOR hprime recordSeed_three_le

/-- The sole task-specific axiom, explicitly authorized by the user. -/
axiom RECORD_SEED_IS_PRIME : Nat.Prime recordSeed

/-- Fixed-seed endpoint, conditional on RECORD_SEED_IS_PRIME. -/
theorem RECORD_SEEDED_ADMISSIBLE_PRIME :
    Admissible recordSeed recordSuccessor :=
  record_seed_admissible_of_prime RECORD_SEED_IS_PRIME

/-- The exact selected integer is prime and exceeds the input seed. -/
theorem RECORD_SEEDED_LARGER_PRIME :
    Nat.Prime recordSuccessor ∧ recordSeed < recordSuccessor :=
  ⟨RECORD_SUCCESSOR_PRIME, primeStep_gt RECORD_SEED_IS_PRIME⟩

/-- An explicit candidate can use the same seed axiom, but must provide
its own size and divisibility proofs. This theorem supplies no such candidate. -/
theorem RECORD_SEEDED_DIVISOR_CERTIFICATE
    {d : ℕ} (hd_one : 1 < d)
    (hd_small : d < (2 * recordSeed + 1) ^ 2)
    (hd_div : d ∣ mersenne recordSeed) : Admissible recordSeed d :=
  small_mersenne_divisor_admissible
    RECORD_SEED_IS_PRIME recordSeed_three_le hd_one hd_small hd_div

/-- Every stage is prime, with quantitative growth, under the same seed axiom. -/
theorem RECORD_SEEDED_PRIME_CHAIN (n : ℕ) :
    Nat.Prime (primeChain recordSeed n) ∧
    2 ^ n * (recordSeed + 1) ≤ primeChain recordSeed n + 1 :=
  ⟨(primeChain_invariant RECORD_SEED_IS_PRIME recordSeed_three_le n).1,
    primeChain_growth RECORD_SEED_IS_PRIME recordSeed_three_le n⟩

end PrimeSeedAdmissibility
