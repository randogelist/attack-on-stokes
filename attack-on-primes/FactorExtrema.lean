import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# Structural extrema of the divisor lattice

This module separates three different extremal operations:

* `Nat.minFac n`: the least prime divisor;
* `maxPrimeFactor n`: the greatest prime divisor;
* `maxProperFactor n`: the greatest proper divisor.

The greatest proper divisor is not an independent prime-support endpoint: it
is exactly the divisor-complement of `Nat.minFac n`.  The least and greatest
prime divisors are the least and greatest atoms, while division into `n`
produces their complementary greatest and least prime coatoms.

The file is universal in `n`; it contains no chosen numerical example and no
computational-compression claim.  It is prepared source, not a native work
pass or final certification claim.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema

/-- The greatest proper divisor, expressed intrinsically through the least
prime divisor. -/
def maxProperFactor (n : ℕ) : ℕ :=
  n / n.minFac

/-- The greatest prime divisor.  The fallback value at `0` and `1` is `1`;
all structural theorems below assume `1 < n`. -/
def maxPrimeFactor (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 1

/-- The coatom complementary to the greatest prime divisor. -/
def leastPrimeCoatom (n : ℕ) : ℕ :=
  n / maxPrimeFactor n

/-- Prime atoms of the divisor lattice. -/
def IsPrimeAtom (n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ n

/-- A least prime atom. -/
def IsLeastPrimeAtom (n p : ℕ) : Prop :=
  IsPrimeAtom n p ∧ ∀ q, IsPrimeAtom n q → p ≤ q

/-- A greatest prime atom. -/
def IsGreatestPrimeAtom (n p : ℕ) : Prop :=
  IsPrimeAtom n p ∧ ∀ q, IsPrimeAtom n q → q ≤ p

/-- A prime coatom is the divisor complement of a prime atom. -/
def IsPrimeCoatom (n c : ℕ) : Prop :=
  ∃ p, IsPrimeAtom n p ∧ c = n / p

/-- Exact complement product for the least atom. -/
theorem minFac_mul_maxProperFactor (n : ℕ) :
    n.minFac * maxProperFactor n = n := by
  simpa [maxProperFactor] using Nat.mul_div_cancel' (Nat.minFac_dvd n)

/-- The complementary factor is itself a divisor. -/
theorem maxProperFactor_dvd (n : ℕ) : maxProperFactor n ∣ n := by
  exact Nat.div_dvd_of_dvd (Nat.minFac_dvd n)

/-- For a nontrivial integer, the complementary factor is proper. -/
theorem maxProperFactor_lt {n : ℕ} (hn : 1 < n) :
    maxProperFactor n < n := by
  unfold maxProperFactor
  exact Nat.div_lt_self (by omega)
    (Nat.minFac_prime (by omega : n ≠ 1)).one_lt

/-- `maxProperFactor n` belongs to the proper-divisor finset. -/
theorem maxProperFactor_mem_properDivisors {n : ℕ} (hn : 1 < n) :
    maxProperFactor n ∈ n.properDivisors := by
  exact Nat.mem_properDivisors.mpr
    ⟨maxProperFactor_dvd n, maxProperFactor_lt hn⟩

/-- Every proper divisor is bounded by the complement of `Nat.minFac n`. -/
theorem le_maxProperFactor_of_dvd_lt {n d : ℕ} (hn : 1 < n)
    (hd : d ∣ n) (hlt : d < n) : d ≤ maxProperFactor n := by
  have hnpos : 0 < n := by omega
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hnpos
  have hfactor : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hquotpos : 0 < n / d :=
    Nat.div_pos (Nat.le_of_dvd hnpos hd) hdpos
  have hquot_ne_one : n / d ≠ 1 := by
    intro h
    rw [h, mul_one] at hfactor
    omega
  have hquot_two : 2 ≤ n / d := by omega
  have hquot_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hd
  have hmin : n.minFac ≤ n / d :=
    Nat.minFac_le_of_dvd hquot_two hquot_dvd
  apply (Nat.le_div_iff_mul_le (Nat.minFac_pos n)).2
  calc
    d * n.minFac ≤ d * (n / d) := Nat.mul_le_mul_left d hmin
    _ = n := hfactor

/-- Intrinsic greatest-proper-divisor characterization. -/
theorem MAX_PROPER_FACTOR_CHARACTERIZATION {n : ℕ} (hn : 1 < n) :
    maxProperFactor n ∈ n.properDivisors ∧
      ∀ d ∈ n.properDivisors, d ≤ maxProperFactor n := by
  refine ⟨maxProperFactor_mem_properDivisors hn, ?_⟩
  intro d hd
  exact le_maxProperFactor_of_dvd_lt hn
    (Nat.mem_properDivisors.mp hd).1
    (Nat.mem_properDivisors.mp hd).2

/-- Primality is equivalent to having no nontrivial proper complement. -/
theorem maxProperFactor_eq_one_iff_prime {n : ℕ} (hn : 1 < n) :
    maxProperFactor n = 1 ↔ n.Prime := by
  constructor
  · intro h
    have hprod := minFac_mul_maxProperFactor n
    rw [h, mul_one] at hprod
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    simpa [hprod] using hp
  · intro hp
    rw [maxProperFactor, hp.minFac_eq]
    exact Nat.div_self hp.pos

/-- The greatest prime divisor is a member of the prime support. -/
theorem maxPrimeFactor_mem {n : ℕ} (hn : 1 < n) :
    maxPrimeFactor n ∈ n.primeFactors := by
  classical
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  rw [maxPrimeFactor, dif_pos hne]
  exact Finset.max'_mem _ _

/-- The greatest prime factor is prime. -/
theorem maxPrimeFactor_prime {n : ℕ} (hn : 1 < n) :
    (maxPrimeFactor n).Prime :=
  Nat.prime_of_mem_primeFactors (maxPrimeFactor_mem hn)

/-- The greatest prime factor divides the integer. -/
theorem maxPrimeFactor_dvd {n : ℕ} (hn : 1 < n) :
    maxPrimeFactor n ∣ n :=
  Nat.dvd_of_mem_primeFactors (maxPrimeFactor_mem hn)

/-- Every prime divisor is below `maxPrimeFactor n`. -/
theorem primeFactor_le_maxPrimeFactor {n p : ℕ} (hn : 1 < n)
    (hp : p ∈ n.primeFactors) : p ≤ maxPrimeFactor n := by
  classical
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  rw [maxPrimeFactor, dif_pos hne]
  exact Finset.le_max' _ _ hp

/-- The least prime factor belongs to prime support. -/
theorem minFac_mem_primeFactors {n : ℕ} (hn : 1 < n) :
    n.minFac ∈ n.primeFactors := by
  exact (Nat.minFac_prime (by omega : n ≠ 1)).mem_primeFactors
    (Nat.minFac_dvd n) (by omega)

/-- The two prime-support endpoints are ordered. -/
theorem minFac_le_maxPrimeFactor {n : ℕ} (hn : 1 < n) :
    n.minFac ≤ maxPrimeFactor n :=
  primeFactor_le_maxPrimeFactor hn (minFac_mem_primeFactors hn)

/-- `Nat.minFac n` is the least prime atom. -/
theorem minFac_isLeastPrimeAtom {n : ℕ} (hn : 1 < n) :
    IsLeastPrimeAtom n n.minFac := by
  refine ⟨⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩, ?_⟩
  intro q hq
  exact Nat.minFac_le_of_dvd hq.1.two_le hq.2

/-- `maxPrimeFactor n` is the greatest prime atom. -/
theorem maxPrimeFactor_isGreatestPrimeAtom {n : ℕ} (hn : 1 < n) :
    IsGreatestPrimeAtom n (maxPrimeFactor n) := by
  refine ⟨⟨maxPrimeFactor_prime hn, maxPrimeFactor_dvd hn⟩, ?_⟩
  intro q hq
  apply primeFactor_le_maxPrimeFactor hn
  exact hq.1.mem_primeFactors hq.2 (by omega)

/-- Exact complement product for the greatest atom. -/
theorem maxPrimeFactor_mul_leastPrimeCoatom {n : ℕ} (hn : 1 < n) :
    maxPrimeFactor n * leastPrimeCoatom n = n := by
  simpa [leastPrimeCoatom] using Nat.mul_div_cancel' (maxPrimeFactor_dvd hn)

/-- The complement of the greatest atom is a divisor. -/
theorem leastPrimeCoatom_dvd {n : ℕ} (hn : 1 < n) :
    leastPrimeCoatom n ∣ n := by
  exact Nat.div_dvd_of_dvd (maxPrimeFactor_dvd hn)

/-- The complement of the greatest atom is proper. -/
theorem leastPrimeCoatom_lt {n : ℕ} (hn : 1 < n) :
    leastPrimeCoatom n < n := by
  unfold leastPrimeCoatom
  exact Nat.div_lt_self (by omega) (maxPrimeFactor_prime hn).one_lt

/-- The two extremal atoms generate the two complementary prime coatoms. -/
theorem extremal_prime_coatoms {n : ℕ} (hn : 1 < n) :
    IsPrimeCoatom n (leastPrimeCoatom n) ∧
      IsPrimeCoatom n (maxProperFactor n) := by
  constructor
  · exact ⟨maxPrimeFactor n,
      ⟨maxPrimeFactor_prime hn, maxPrimeFactor_dvd hn⟩, rfl⟩
  · exact ⟨n.minFac,
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩, rfl⟩

/-- For a prime, both prime-support endpoints coincide with the integer. -/
theorem maxPrimeFactor_eq_self_of_prime {p : ℕ} (hp : p.Prime) :
    maxPrimeFactor p = p := by
  apply le_antisymm
  · exact Nat.le_of_dvd hp.pos (maxPrimeFactor_dvd hp.one_lt)
  · apply primeFactor_le_maxPrimeFactor hp.one_lt
    exact hp.mem_primeFactors (dvd_refl p) hp.ne_zero

/-- The four-corner structural package. -/
structure FactorCorners (n : ℕ) where
  leastAtom : ℕ
  greatestAtom : ℕ
  leastCoatom : ℕ
  greatestCoatom : ℕ
  leastAtom_mul_greatestCoatom : leastAtom * greatestCoatom = n
  greatestAtom_mul_leastCoatom : greatestAtom * leastCoatom = n
  atom_order : leastAtom ≤ greatestAtom

/-- Canonical four corners of the divisor lattice. -/
def canonicalFactorCorners {n : ℕ} (hn : 1 < n) : FactorCorners n where
  leastAtom := n.minFac
  greatestAtom := maxPrimeFactor n
  leastCoatom := leastPrimeCoatom n
  greatestCoatom := maxProperFactor n
  leastAtom_mul_greatestCoatom := minFac_mul_maxProperFactor n
  greatestAtom_mul_leastCoatom := maxPrimeFactor_mul_leastPrimeCoatom hn
  atom_order := minFac_le_maxPrimeFactor hn

end FactorExtrema
