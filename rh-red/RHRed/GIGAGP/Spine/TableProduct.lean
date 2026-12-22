import Mathlib.Data.Nat.Factorization.Basic

/-! Prime-power products and divisibility at a fixed scale. -/
set_option autoImplicit false

namespace GPArithmetic
noncomputable section

/-- The integer formed from the prime powers in the table. -/
def C (κ : ℕ →₀ ℕ) : ℕ := κ.prod (· ^ ·)

/-- The divisibility assertion at one scale. -/
def GIGA_GP (b : ℕ) (κ : ℕ →₀ ℕ) : Prop := b ∣ C κ

variable {κ : ℕ →₀ ℕ}

theorem C_ne_zero (hκ : ∀ p ∈ κ.support, Nat.Prime p) : C κ ≠ 0 := by
  unfold C
  rw [Finsupp.prod_ne_zero_iff]
  exact fun p hp => pow_ne_zero _ (hκ p hp).ne_zero

theorem factorization_C (hκ : ∀ p ∈ κ.support, Nat.Prime p) :
    (C κ).factorization = κ :=
  Nat.prod_pow_factorization_eq_self hκ

end
end GPArithmetic
