import OddZetaConditional.Zeta7PrimeCarry
import OddZetaConditional.Zeta7ResidueWitness
import OddZetaConditional.Zeta7CarryWindow
import OddZetaConditional.Zeta7CarryBounds
import OddZetaConditional.Zeta7FastEuler
import OddZetaConditional.Zeta7PrimeCut
import OddZetaConditional.Zeta7CarryEquivalence

/-!
# Integration target for exact carry arithmetic

The prime bridge, denominator-scaled residue extraction, and exact
zero-carry window refer to the same actual rounded Euler sequence.
All cofinal conclusions below retain their arithmetic certificate.

Assigned native work checks are distinct from production dual admission.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7CarryArithmetic

open Zeta7EulerCertificate Zeta7RoundedEuler Zeta7CarryWitness
open Zeta7PrimeCarry Zeta7ResidueWitness
open Zeta7CarryBounds Zeta7FastEuler

/-- In the strict carry interval, divisibility by the next factorial
multiplier is equivalent to being zero. -/
theorem carry_eq_zero_iff_next_emod_eq_zero (k : ℕ) (hk : 2 ≤ k) :
    eulerCarry k = 0 ↔ roundedEuler (k + 1) % ((k : ℤ) + 1) = 0 := by
  have hmod := carry_emod_eq_next_of_dvd k ((k : ℤ) + 1) (dvd_refl _)
  constructor
  · intro hz
    rw [← hmod, hz, Int.zero_emod]
  · intro hz
    have hdiv : ((k : ℤ) + 1) ∣ eulerCarry k := by
      apply Int.dvd_iff_emod_eq_zero.mpr
      rw [hmod, hz]
    obtain ⟨a, ha⟩ := hdiv
    have hb := eulerCarry_bounds k hk
    have hm : 0 ≤ (k : ℤ) + 1 := by positivity
    have ha0 : a = 0 := by
      by_contra hne
      have hcases : a ≤ -1 ∨ 1 ≤ a := by omega
      rcases hcases with hneg | hpos
      · have hmul := mul_le_mul_of_nonneg_left hneg hm
        nlinarith only [ha, hb.1, hmul]
      · have hmul := mul_le_mul_of_nonneg_left hpos hm
        nlinarith only [ha, hb.2, hmul]
    simpa only [ha0, mul_zero] using ha

/-- For every index at least two, the single next-index residue check
detects exactly the nonzero carries, with no prime restriction. -/
theorem roundedResidueCheck_succ_iff_carry (k : ℕ) (hk : 2 ≤ k) :
    roundedResidueCheck (k + 1) ((k : ℤ) + 1) = true ↔ eulerCarry k ≠ 0 := by
  rw [roundedResidueCheck_iff (k + 1) ((k : ℤ) + 1) (by positivity)]
  constructor
  · intro hmod hz
    exact hmod ((carry_eq_zero_iff_next_emod_eq_zero k hk).1 hz)
  · intro hcarry hz
    exact hcarry ((carry_eq_zero_iff_next_emod_eq_zero k hk).2 hz)

/-- OPEN arithmetic input over all indices, equivalent to cofinal carries. -/
def CofinalRoundedResidueCertificate : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, max N 2 ≤ k ∧
    roundedResidueCheck (k + 1) ((k : ℤ) + 1) = true

theorem cofinalRoundedResidue_iff_cofinalCarry :
    CofinalRoundedResidueCertificate ↔ CofinalCarryCertificate := by
  constructor
  · intro h N
    obtain ⟨k, hk, hr⟩ := h N
    exact ⟨k, hk, (roundedResidueCheck_succ_iff_carry k
      (le_trans (le_max_right N 2) hk)).1 hr⟩
  · intro h N
    obtain ⟨k, hk, hc⟩ := h N
    exact ⟨k, hk, (roundedResidueCheck_succ_iff_carry k
      (le_trans (le_max_right N 2) hk)).2 hc⟩

theorem ZETA7_IRRATIONAL_OF_COFINAL_ROUNDED_RESIDUES
    (C : CofinalRoundedResidueCertificate) : Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_COFINAL_CARRY
    (cofinalRoundedResidue_iff_cofinalCarry.1 C)

/-- Full equivalence with the actual irrationality question. This theorem
does not construct the cofinal residue certificate. -/
theorem ZETA7_ROUNDED_RESIDUE_IFF :
    CofinalRoundedResidueCertificate ↔ Irrational (oddZeta 3) :=
  cofinalRoundedResidue_iff_cofinalCarry.trans Zeta7CarryEquivalence.ZETA7_CARRY_IFF

/-- The scaled-modulus test at a prime produces an explicit local witness. -/
theorem primeResidueCheck_gives_witness (p : ℕ) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hcheck : roundedResidueCheck p (p : ℤ) = true) :
    eulerCheck (p - 1) ((p - 1) * (p - 1)) = true ∨
      eulerCheck p (p * p) = true := by
  apply prime_nondivisibility_gives_witness p hp hp3
  intro hdiv
  have hpZ : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  exact ((roundedResidueCheck_iff p (p : ℤ) hpZ).1 hcheck)
    (Int.dvd_iff_emod_eq_zero.mp hdiv)

/-- OPEN sufficient arithmetic certificate expressed as an executable check. -/
def CofinalPrimeResidueCertificate : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧
    roundedResidueCheck p (p : ℤ) = true

theorem cofinalPrimeResidue_iff_primeCarry :
    CofinalPrimeResidueCertificate ↔ CofinalPrimeCarryCertificate := by
  constructor
  · intro h N
    obtain ⟨p, hNp, hp, hc⟩ := h N
    have hpZ : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    refine ⟨p, hNp, hp, ?_⟩
    intro hd
    exact ((roundedResidueCheck_iff p (p : ℤ) hpZ).1 hc)
      (Int.dvd_iff_emod_eq_zero.mp hd)
  · intro h N
    obtain ⟨p, hNp, hp, hd⟩ := h N
    have hpZ : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    refine ⟨p, hNp, hp, (roundedResidueCheck_iff p (p : ℤ) hpZ).2 ?_⟩
    exact fun hz => hd (Int.dvd_iff_emod_eq_zero.mpr hz)

theorem ZETA7_IRRATIONAL_OF_COFINAL_PRIME_RESIDUES
    (C : CofinalPrimeResidueCertificate) : Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_COFINAL_PRIME_CARRY
    (cofinalPrimeResidue_iff_primeCarry.1 C)

/-- A zero prime residue can occur; finite tests do not assert positivity
of every carry or success at every prime. -/
theorem roundedEuler_seven_mod_seven : roundedEuler 7 % (7 : ℤ) = 0 := by
  rw [roundedEuler_seven]
  norm_num

/-- The strict carry bound upgrades the zero residue to a zero carry. -/
theorem eulerCarry_six : eulerCarry 6 = 0 := by
  apply (carry_eq_zero_iff_next_emod_eq_zero 6 (by norm_num)).2
  exact roundedEuler_seven_mod_seven

theorem roundedEuler_eleven_mod_eleven : roundedEuler 11 % (11 : ℤ) = 9 := by
  rw [roundedEuler_eleven]
  norm_num

theorem prime_seed_eleven : Nat.Prime 11 ∧ ¬ (11 : ℤ) ∣ roundedEuler 11 := by
  constructor
  · norm_num
  · intro hd
    have hz := Int.dvd_iff_emod_eq_zero.mp hd
    rw [roundedEuler_eleven_mod_eleven] at hz
    norm_num at hz

theorem eulerCarry_ten_ne_zero : eulerCarry 10 ≠ 0 := by
  exact predecessor_carry_ne_zero 11 (by norm_num) prime_seed_eleven.2

/-- An actual witness at index ten or eleven, without a cofinal assumption. -/
theorem diagonal_witness_up_to_ten (N : ℕ) (hN : N ≤ 10) :
    ∃ k : ℕ, max N 2 ≤ k ∧ eulerCheck k (k * k) = true := by
  obtain ⟨hl, _, hc⟩ := primeWitnessIndex_spec 11 prime_seed_eleven.1
    (by norm_num) prime_seed_eleven.2
  refine ⟨primeWitnessIndex 11, ?_, hc⟩
  have hten : 10 ≤ primeWitnessIndex 11 := by simpa using hl
  exact le_trans (max_le hN (by norm_num)) hten

end AttackOnZeta.Zeta7CarryArithmetic
