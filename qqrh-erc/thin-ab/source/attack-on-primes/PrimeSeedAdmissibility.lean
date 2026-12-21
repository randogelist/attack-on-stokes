import PrimeSeedPrimality
import Mathlib.FieldTheory.Finite.Basic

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

end PrimeSeedAdmissibility
