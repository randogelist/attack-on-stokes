import Zeta7Native.PrimeCost_uncompiled
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
Exact all-base compatibility of the native primality and valuation kernel.
The zero and composite cases are essential: RE-02 quantifies over every
natural p, not only primes. This is a prepared compatibility proof, not
a discharged Smith or Kummer estimate.
-/

set_option autoImplicit false

namespace Zeta7Spine.NativePrimeCostCompatibility

open Zeta7Native

theorem isPrimeCore_iff_prime (p : Nat) :
    isPrimeCore p = true ↔ Nat.Prime p :=
  (isPrimeCore_eq_true p).trans Nat.prime_def_lt'.symm

theorem primeCostCore_eq_factorization (n p : Nat) :
    primeCostCore n p = n.factorization p := by
  by_cases hn : n = 0
  · subst n
    simp [primeCostCore]
  · by_cases hp : Nat.Prime p
    · have hp' := (isPrimeCore_iff_prime p).mpr hp
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      apply Nat.le_antisymm
      · apply (hp.pow_dvd_iff_le_factorization hn).mp
        exact (le_primeCostCore_iff n p _ hpos hp').mp (Nat.le_refl _)
      · apply (le_primeCostCore_iff n p _ hpos hp').mpr
        exact (hp.pow_dvd_iff_le_factorization hn).mpr (Nat.le_refl _)
    · rw [primeCostCore_of_not_prime n p
          (fun h => hp ((isPrimeCore_iff_prime p).mp h)),
        Nat.factorization_eq_zero_of_not_prime n hp]

end Zeta7Spine.NativePrimeCostCompatibility
