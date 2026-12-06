import Mathlib.NumberTheory.LucasLehmer

/-!
# Unconditional primality of the selected Mersenne divisor

Prepared for Lean 4.33.0 and mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d.

STATIC SOURCE CANDIDATE: no compilation or kernel audit has been performed.

The selected number is `Nat.minFac (2 ^ (2 ^ 136279841 - 1) - 1)`.
Its primality requires only that the number being factored is greater than
one. In particular, this module does not assume primality of the seed
`2 ^ 136279841 - 1`.

The least prime factor remains symbolic. These theorems do not evaluate it,
do not prove it larger than the seed, and do not establish a new numerical
prime record. The stronger order and growth conclusions belong to the
separate development that has primality of the seed as an explicit input.

This module introduces no axioms and contains no admitted proofs.
-/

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

/-- The exact fixed seed, kept in symbolic Mersenne form. -/
def recordSeed : ℕ := mersenne 136279841

/-- Only the small exponent inequality `2 ≤ 136279841` is decided. -/
theorem recordSeed_three_le : 3 ≤ recordSeed := by
  change mersenne 2 ≤ mersenne 136279841
  exact mersenne_le_mersenne.mpr (by decide)

/-- The selected factor of the Mersenne number whose exponent is the seed. -/
def recordSuccessor : ℕ := primeStep recordSeed

/-- Primality of the exact selected integer, with no seed-primality premise. -/
theorem RECORD_SUCCESSOR_PRIME : Nat.Prime recordSuccessor := by
  change Nat.Prime (primeStep recordSeed)
  exact primeStep_prime_of_one_lt
    (lt_of_lt_of_le (by decide : 1 < 3) recordSeed_three_le)

end PrimeSeedAdmissibility
