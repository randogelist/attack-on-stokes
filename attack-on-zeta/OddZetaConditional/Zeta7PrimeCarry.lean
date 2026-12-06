import OddZetaConditional.Zeta7CarryWitness

/-!
# Prime-indexed carry witnesses

A divisor of k+1 removes the previous rounded value from the carry
congruence. At k=p-1, nondivisibility of the next rounded integer by p
therefore supplies a local diagonal witness. Cofinal prime nondivisibility
is retained as an explicit arithmetic input, not proved by this bridge.

PREPARED_SOURCE: this extension has not yet been natively elaborated.
The p=5 seed reuses the existing exact rounded-value theorem.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7PrimeCarry

open Zeta7EulerCertificate Zeta7RoundedEuler Zeta7CarryWitness

/-- Any divisor of k+1 removes the previous term from the carry residue.
No primality or positivity hypothesis on the modulus is needed. -/
theorem carry_emod_eq_next_of_dvd (k : ℕ) (d : ℤ)
    (hd : d ∣ (k : ℤ) + 1) :
    eulerCarry k % d = roundedEuler (k + 1) % d := by
  obtain ⟨a, ha⟩ := hd
  unfold eulerCarry
  rw [ha, Int.mul_assoc, Int.sub_mul_emod_self_left]

theorem carry_dvd_iff_next_of_dvd (k : ℕ) (d : ℤ)
    (hd : d ∣ (k : ℤ) + 1) :
    d ∣ eulerCarry k ↔ d ∣ roundedEuler (k + 1) := by
  simp only [Int.dvd_iff_emod_eq_zero, carry_emod_eq_next_of_dvd k d hd]

theorem nonzero_carry_of_next_not_dvd (k : ℕ) (d : ℤ)
    (hd : d ∣ (k : ℤ) + 1)
    (hnext : ¬ d ∣ roundedEuler (k + 1)) :
    eulerCarry k ≠ 0 := by
  intro hzero
  apply hnext
  apply (carry_dvd_iff_next_of_dvd k d hd).mp
  rw [hzero]
  exact dvd_zero d

/-- The predecessor identity holds for every positive natural modulus. -/
theorem predecessor_carry_emod (p : ℕ) (hp : 1 ≤ p) :
    eulerCarry (p - 1) % (p : ℤ) = roundedEuler p % (p : ℤ) := by
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have heZ : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by
    exact_mod_cast he
  have hd : (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) + 1 := by
    simpa only [heZ] using (dvd_refl (p : ℤ))
  simpa only [he] using carry_emod_eq_next_of_dvd (p - 1) (p : ℤ) hd

theorem predecessor_carry_ne_zero (p : ℕ) (hp : 1 ≤ p)
    (hnext : ¬ (p : ℤ) ∣ roundedEuler p) :
    eulerCarry (p - 1) ≠ 0 := by
  intro hzero
  apply hnext
  apply Int.dvd_iff_emod_eq_zero.mpr
  rw [← predecessor_carry_emod p hp, hzero, Int.zero_emod]

/-- A prime-indexed certificate supplies a successful checker at p-1 or p.
The lower bound excludes the finite index p=2 from the carry receiver. -/
theorem prime_nondivisibility_gives_witness (p : ℕ)
    (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hnext : ¬ (p : ℤ) ∣ roundedEuler p) :
    eulerCheck (p - 1) ((p - 1) * (p - 1)) = true ∨
      eulerCheck p (p * p) = true := by
  have hp1 : 1 ≤ p := by have := hp.pos; omega
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp1
  have hcarry := predecessor_carry_ne_zero p hp1 hnext
  simpa only [he] using
    nonzero_carry_gives_witness (p - 1) (by omega) hcarry

/-- Execute the existing two-index selector on a prime predecessor. -/
def primeWitnessIndex (p : ℕ) : ℕ := carryWitnessIndex (p - 1)

theorem primeWitnessIndex_spec (p : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hnext : ¬ (p : ℤ) ∣ roundedEuler p) :
    p - 1 ≤ primeWitnessIndex p ∧ primeWitnessIndex p ≤ p ∧
      eulerCheck (primeWitnessIndex p)
        (primeWitnessIndex p * primeWitnessIndex p) = true := by
  have hp1 : 1 ≤ p := by have := hp.pos; omega
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp1
  have hcarry := predecessor_carry_ne_zero p hp1 hnext
  simpa only [primeWitnessIndex, he] using
    carryWitnessIndex_spec (p - 1) (by omega) hcarry

/-- OPEN sufficient arithmetic input. This prime-indexed condition is
stronger than the unrestricted cofinal carry condition used by the receiver. -/
def CofinalPrimeCarryCertificate : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ ¬ (p : ℤ) ∣ roundedEuler p

theorem cofinalCarryCertificate_of_primes (C : CofinalPrimeCarryCertificate) :
    CofinalCarryCertificate := by
  intro N
  obtain ⟨p, hpN, hp, hnext⟩ := C (max (N + 1) 3)
  have hNp : N + 1 ≤ p := le_trans (le_max_left (N + 1) 3) hpN
  have hp3 : 3 ≤ p := le_trans (le_max_right (N + 1) 3) hpN
  have hp1 : 1 ≤ p := by have := hp.pos; omega
  refine ⟨p - 1, ?_, predecessor_carry_ne_zero p hp1 hnext⟩
  exact max_le (by omega) (by omega)

/-- Conditional receiver for the actual zeta value. The cofinal prime
certificate remains an argument; no nonvanishing family is asserted. -/
theorem ZETA7_IRRATIONAL_OF_COFINAL_PRIME_CARRY
    (C : CofinalPrimeCarryCertificate) : Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_COFINAL_CARRY (cofinalCarryCertificate_of_primes C)

/-- The existing exact t_5=121 theorem supplies the prime residue 1. -/
theorem roundedEuler_five_mod_five : roundedEuler 5 % (5 : ℤ) = 1 := by
  rw [roundedEuler_five]
  norm_num

theorem prime_seed_five : Nat.Prime 5 ∧ ¬ (5 : ℤ) ∣ roundedEuler 5 := by
  constructor
  · norm_num
  · intro hdiv
    have hzero := Int.dvd_iff_emod_eq_zero.mp hdiv
    rw [roundedEuler_five_mod_five] at hzero
    norm_num at hzero

end AttackOnZeta.Zeta7PrimeCarry
