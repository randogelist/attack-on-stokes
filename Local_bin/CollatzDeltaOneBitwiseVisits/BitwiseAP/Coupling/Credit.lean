-- Adapted from Rahil Banthia, copyright 2026, Apache-2.0.
-- Lean 4.33 extraction with local namespaces. See THIRD_PARTY/BitwiseAP.txt.
module

public import BitwiseAP.Coupling.Parameters
import all BitwiseAP.Coupling.Holding
import Mathlib.NumberTheory.Multiplicity

/-!
# A common-parity credit for arbitrary count gaps

The exponent of two in the doubled-gap difference is one less than
the fee. This gives enough common halvings at every positive gap.
-/

@[expose] public section

namespace BitwiseAP.Fuse.Linear

/-- Zero credit at a tie. Otherwise use the fee as the halving budget. -/
def hld (k : ℕ) (d : ℤ) : ℕ :=
  if k = 0 then 0 else holdCredit (fee k) (3 ^ k - 1) d

private theorem fee_suffices {k : ℕ} (hk : 0 < k) :
    ¬ (2 : ℕ) ^ fee k ∣ 3 ^ k - 1 := by
  have hn : k + k ≠ 0 := by omega
  have he : Even (k + k) := ⟨k, rfl⟩
  have hp : 1 < (3 : ℕ) ^ (k + k) := one_lt_pow₀ (by norm_num) hn
  have hv : padicValNat 2 (k + k) = 1 + padicValNat 2 k := by
    rw [← two_mul, padicValNat.mul (by norm_num) hk.ne', padicValNat_self]
  have hl := padicValNat.pow_two_sub_one (x := 3) (by norm_num) (by norm_num) hn he
  have h4 : padicValNat 2 (3 + 1) = 2 := padicValNat.prime_pow (p := 2) 2
  have h2 : padicValNat 2 (3 - 1) = 1 := padicValNat.prime_pow (p := 2) 1
  rw [h4, h2, hv] at hl
  intro hd
  have hh : (2 : ℕ) ^ fee k ∣ 3 ^ (k + k) - 1 := by
    have hfact : (3 : ℕ) ^ (k + k) - 1 = (3 ^ k - 1) * (3 ^ k + 1) := by
      rw [pow_add, Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    rw [hfact]
    exact dvd_mul_of_dvd_left hd _
  have hle := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hp)).mp hh
  unfold fee at hle
  omega

/-- The two children at a common parity lose one unit of credit on average. -/
theorem holding : Holding hld := by
  constructor
  · intro k hk d
    rw [hld, ite_eq_right hk.ne']
    exact credit_le (fee_suffices hk) d
  · intro k hk d hd
    rw [hld, ite_eq_right hk.ne']
    exact credit_odd (fee_suffices hk) (coeff_even k) hd
  · intro k hk d u w hu hw
    simp only [hld, ite_eq_right hk.ne']
    apply split_credit (fee_suffices hk) (coeff_even k) hu
    have hpos : 1 ≤ (3 : ℕ) ^ k := one_le_pow₀ (by norm_num)
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    omega

end BitwiseAP.Fuse.Linear
end
