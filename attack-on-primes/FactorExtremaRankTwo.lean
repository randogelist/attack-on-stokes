import FactorExtremaRank
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# Rank-two characterization of extremal prime factors

For a composite integer `n`, the product of the least and greatest prime
factors is at most `n`.  Equality holds exactly when `Ω(n) = 2`, i.e. when
`n` is a product of two primes counted with multiplicity.  Prime squares are
included.

The proof uses the coatom rank identity.  When `Ω(n) = 2`, the greatest proper
divisor has rank one and is therefore prime; maximality then identifies it
with the greatest prime factor.

Prepared source is universal and example-free. It is not a native work pass or
final certification claim.
-/

set_option autoImplicit false
noncomputable section

open scoped ArithmeticFunction.Omega

namespace FactorExtrema
namespace RankTwo

/-- The least prime coatom is one exactly for a prime integer. -/
theorem leastPrimeCoatom_eq_one_iff_prime {n : ℕ} (hn : 1 < n) :
    leastPrimeCoatom n = 1 ↔ n.Prime := by
  constructor
  · intro h
    have hprod := maxPrimeFactor_mul_leastPrimeCoatom hn
    rw [h, mul_one] at hprod
    have hp := maxPrimeFactor_prime hn
    simpa [hprod] using hp
  · intro hp
    unfold leastPrimeCoatom
    rw [maxPrimeFactor_eq_self_of_prime hp]
    exact Nat.div_self hp.pos

/-- For a composite nontrivial integer, the least prime coatom is itself
nontrivial. -/
theorem two_le_leastPrimeCoatom_of_composite {n : ℕ} (hn : 1 < n)
    (hcomp : ¬n.Prime) :
    2 ≤ leastPrimeCoatom n := by
  have hpos : 0 < leastPrimeCoatom n := by
    unfold leastPrimeCoatom
    exact Nat.div_pos
      (Nat.le_of_dvd (by omega) (maxPrimeFactor_dvd hn))
      (maxPrimeFactor_prime hn).pos
  have hne : leastPrimeCoatom n ≠ 1 := by
    intro h
    exact hcomp ((leastPrimeCoatom_eq_one_iff_prime hn).mp h)
  omega

/-- The greatest prime factor is a proper divisor of a composite integer. -/
theorem maxPrimeFactor_lt_of_composite {n : ℕ} (hn : 1 < n)
    (hcomp : ¬n.Prime) :
    maxPrimeFactor n < n := by
  have hle : maxPrimeFactor n ≤ n :=
    Nat.le_of_dvd (by omega) (maxPrimeFactor_dvd hn)
  have hne : maxPrimeFactor n ≠ n := by
    intro h
    have hp := maxPrimeFactor_prime hn
    rw [h] at hp
    exact hcomp hp
  exact lt_of_le_of_ne hle hne

/-- Extremal prime factors satisfy the universal composite bound. -/
theorem MIN_MAX_PRIME_PRODUCT_LE {n : ℕ} (hn : 1 < n)
    (hcomp : ¬n.Prime) :
    n.minFac * maxPrimeFactor n ≤ n := by
  have hmin : n.minFac ≤ leastPrimeCoatom n :=
    Nat.minFac_le_of_dvd
      (two_le_leastPrimeCoatom_of_composite hn hcomp)
      (leastPrimeCoatom_dvd hn)
  calc
    n.minFac * maxPrimeFactor n ≤
        leastPrimeCoatom n * maxPrimeFactor n :=
      Nat.mul_le_mul_right (maxPrimeFactor n) hmin
    _ = n := by
      rw [mul_comm]
      exact maxPrimeFactor_mul_leastPrimeCoatom hn

/-- At rank two, the greatest proper divisor is the greatest prime factor. -/
theorem MAX_PROPER_FACTOR_EQ_MAX_PRIME_OF_OMEGA_EQ_TWO {n : ℕ}
    (hn : 1 < n) (hcomp : ¬n.Prime) (hΩ : Ω n = 2) :
    maxProperFactor n = maxPrimeFactor n := by
  have hcoΩ : Ω (maxProperFactor n) = 1 := by
    calc
      Ω (maxProperFactor n) = Ω n - 1 := Rank.omega_maxProperFactor hn
      _ = 1 := by omega
  have hcoPrime : (maxProperFactor n).Prime :=
    ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hcoΩ
  have hcoMem : maxProperFactor n ∈ n.primeFactors :=
    hcoPrime.mem_primeFactors (maxProperFactor_dvd n) (by omega)
  have hco_le : maxProperFactor n ≤ maxPrimeFactor n :=
    primeFactor_le_maxPrimeFactor hn hcoMem
  have hmaxProperMem : maxPrimeFactor n ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr
      ⟨maxPrimeFactor_dvd hn,
        maxPrimeFactor_lt_of_composite hn hcomp⟩
  have hmax_le : maxPrimeFactor n ≤ maxProperFactor n :=
    (MAX_PROPER_FACTOR_CHARACTERIZATION hn).2
      (maxPrimeFactor n) hmaxProperMem
  exact le_antisymm hco_le hmax_le

/-- Rank two forces equality in the extremal-prime product bound. -/
theorem MIN_MAX_PRIME_PRODUCT_EQ_OF_OMEGA_EQ_TWO {n : ℕ}
    (hn : 1 < n) (hcomp : ¬n.Prime) (hΩ : Ω n = 2) :
    n.minFac * maxPrimeFactor n = n := by
  rw [← MAX_PROPER_FACTOR_EQ_MAX_PRIME_OF_OMEGA_EQ_TWO hn hcomp hΩ]
  exact minFac_mul_maxProperFactor n

/-- Equality in the extremal-prime product bound forces rank two. -/
theorem OMEGA_EQ_TWO_OF_MIN_MAX_PRIME_PRODUCT_EQ {n : ℕ}
    (hn : 1 < n) (h : n.minFac * maxPrimeFactor n = n) :
    Ω n = 2 := by
  calc
    Ω n = Ω (n.minFac * maxPrimeFactor n) :=
      congrArg (fun m : ℕ => Ω m) h.symm
    _ = Ω n.minFac + Ω (maxPrimeFactor n) :=
      ArithmeticFunction.cardFactors_mul
        (Nat.minFac_prime (by omega)).ne_zero
        (maxPrimeFactor_prime hn).ne_zero
    _ = 1 + 1 := by
      rw [ArithmeticFunction.cardFactors_apply_prime
          (Nat.minFac_prime (by omega)),
        ArithmeticFunction.cardFactors_apply_prime
          (maxPrimeFactor_prime hn)]
    _ = 2 := rfl

/-- Exact rank-two equality criterion. -/
theorem MIN_MAX_PRIME_PRODUCT_EQ_IFF_OMEGA_EQ_TWO {n : ℕ}
    (hn : 1 < n) (hcomp : ¬n.Prime) :
    n.minFac * maxPrimeFactor n = n ↔ Ω n = 2 := by
  constructor
  · exact OMEGA_EQ_TWO_OF_MIN_MAX_PRIME_PRODUCT_EQ hn
  · exact MIN_MAX_PRIME_PRODUCT_EQ_OF_OMEGA_EQ_TWO hn hcomp

/-- Bundled rank-two extremal package. -/
def RankTwoExtremaPackage (n : ℕ) : Prop :=
  (¬n.Prime → n.minFac * maxPrimeFactor n ≤ n) ∧
  (¬n.Prime →
    (n.minFac * maxPrimeFactor n = n ↔ Ω n = 2))

/-- Universal rank-two extremal structure for every nontrivial integer. -/
theorem RANK_TWO_EXTREMA_PACKAGE {n : ℕ} (hn : 1 < n) :
    RankTwoExtremaPackage n := by
  constructor
  · intro hcomp
    exact MIN_MAX_PRIME_PRODUCT_LE hn hcomp
  · intro hcomp
    exact MIN_MAX_PRIME_PRODUCT_EQ_IFF_OMEGA_EQ_TWO hn hcomp

end RankTwo
end FactorExtrema
