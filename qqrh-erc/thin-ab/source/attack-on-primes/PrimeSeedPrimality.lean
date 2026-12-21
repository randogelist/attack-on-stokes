import Mathlib.NumberTheory.LucasLehmer

namespace PrimeSeedAdmissibility

/-- Apply `Nat.minFac` to `2 ^ p - 1`; primality for `p > 1` is proved below. -/
def primeStep (p : ℕ) : ℕ := Nat.minFac (mersenne p)

/-- The selected factor is prime whenever the exponent exceeds one.
Primality of the exponent is not required. -/
theorem primeStep_prime_of_one_lt {p : ℕ} (hp : 1 < p) :
    Nat.Prime (primeStep p) := by
  change Nat.Prime (Nat.minFac (mersenne p))
  exact Nat.minFac_prime (ne_of_gt (one_lt_mersenne.mpr hp))

theorem primeStep_dvd (p : ℕ) : primeStep p ∣ mersenne p :=
  Nat.minFac_dvd (mersenne p)

end PrimeSeedAdmissibility
