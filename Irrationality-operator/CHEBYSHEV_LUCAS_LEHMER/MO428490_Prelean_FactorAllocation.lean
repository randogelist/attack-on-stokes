import CHEBYSHEV_LUCAS_LEHMER.MO428490_Prelean_Layer1
import CHEBYSHEV_LUCAS_LEHMER.MO428490_Prelean_Fibonacci
import CHEBYSHEV_LUCAS_LEHMER.MO428490_Prelean_Pell

/-!
MO-428490 factor-allocation pre-Lean bridge.
This file packages the gcd of the two Lucas indices and the exact
common-divisor formula for the c=3 and c=4 Lucas factors.
Static source candidate only; not compiled by Leaner-04.
-/

namespace OMA.MO428490_Prelean_FactorAllocation

open OMA.MO428490_Prelean_Layer1
open OMA.MO428490_Prelean_Fibonacci
open OMA.MO428490_Prelean_Pell

/-- Every common divisor of the half-sum/half-difference indices
also divides both the original exponent M and the test index k. -/
theorem split_indices_gcd_dvd_base_gcd
    (M k : ℕ) (s : LucasTraceSplit M k) :
    Nat.gcd s.A s.B ∣ Nat.gcd M k := by
  apply Nat.dvd_gcd
  · rw [← s.sum_eq]
    exact Nat.dvd_add
      (Nat.gcd_dvd_left s.A s.B)
      (Nat.gcd_dvd_right s.A s.B)
  · rw [← s.diff_eq]
    exact Nat.dvd_sub s.B_le_A
      (Nat.gcd_dvd_left s.A s.B)
      (Nat.gcd_dvd_right s.A s.B)

/-- The common divisor of the two c=3 Lucas factors is exactly
the Lucas term at the gcd of their indices. -/
theorem lucasU3_factor_gcd
    (s : LucasTraceSplit M k) :
    Nat.gcd (lucasU3 s.A) (lucasU3 s.B) =
      lucasU3 (Nat.gcd s.A s.B) :=
  lucasU3_strong_divisibility s.A s.B

/-- The common divisor of the two c=4 Lucas factors is exactly
the Lucas term at the gcd of their indices. -/
theorem lucasU4_factor_gcd
    (s : LucasTraceSplit M k) :
    Nat.gcd (lucasU4 s.A) (lucasU4 s.B) =
      lucasU4 (Nat.gcd s.A s.B) :=
  lucasU4_strong_divisibility s.A s.B

/-- Consequently the common factor is controlled by an index divisor
of gcd(M,k), rather than by the full two indices independently. -/
theorem lucasU3_common_factor_index
    (s : LucasTraceSplit M k) :
    Nat.gcd s.A s.B ∣ Nat.gcd M k :=
  split_indices_gcd_dvd_base_gcd M k s

theorem lucasU4_common_factor_index
    (s : LucasTraceSplit M k) :
    Nat.gcd s.A s.B ∣ Nat.gcd M k :=
  split_indices_gcd_dvd_base_gcd M k s

end OMA.MO428490_Prelean_FactorAllocation
