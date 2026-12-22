import Mathlib.Data.Nat.Factorization.Basic

/-!
# GIGA_GP

At one fixed scale, b is the positive reduced denominator and κ is the
finite table of already rounded prime exponents. Omitted entries are zero.
The arithmetic statement is b ∣ C κ. No choice of the input data is assumed.
-/

set_option autoImplicit false

namespace GPArithmetic

noncomputable section

/-- The integer formed from the prime powers in the table. -/
def C (κ : ℕ →₀ ℕ) : ℕ := κ.prod (· ^ ·)

/-- The divisibility assertion at one scale. -/
def GIGA_GP (b : ℕ) (κ : ℕ →₀ ℕ) : Prop := b ∣ C κ

/-- The part of b left after cancellation. -/
def residual (b : ℕ) (κ : ℕ →₀ ℕ) : ℕ := b / Nat.gcd b (C κ)

variable {b p : ℕ} {κ : ℕ →₀ ℕ}

theorem C_ne_zero (hκ : ∀ p ∈ κ.support, Nat.Prime p) : C κ ≠ 0 := by
  unfold C
  rw [Finsupp.prod_ne_zero_iff]
  exact fun p hp => pow_ne_zero _ (hκ p hp).ne_zero

theorem factorization_C (hκ : ∀ p ∈ κ.support, Nat.Prime p) :
    (C κ).factorization = κ :=
  Nat.prod_pow_factorization_eq_self hκ

theorem GIGA_GP_iff (hb : b ≠ 0) (hκ : ∀ p ∈ κ.support, Nat.Prime p) :
    GIGA_GP b κ ↔ ∀ p : ℕ, p.Prime → b.factorization p ≤ κ p := by
  unfold GIGA_GP
  rw [← Nat.factorization_prime_le_iff_dvd hb (C_ne_zero hκ), factorization_C hκ]

theorem residual_mul_gcd (b : ℕ) (κ : ℕ →₀ ℕ) :
    residual b κ * Nat.gcd b (C κ) = b :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left b (C κ))

theorem residual_ne_zero (hb : b ≠ 0) (κ : ℕ →₀ ℕ) : residual b κ ≠ 0 := by
  intro h
  have he := residual_mul_gcd b κ
  rw [h, zero_mul] at he
  exact hb he.symm

theorem GIGA_GP_iff_residual_eq_one (hb : b ≠ 0) :
    GIGA_GP b κ ↔ residual b κ = 1 := by
  unfold GIGA_GP
  constructor
  · intro h
    have hg : Nat.gcd b (C κ) = b :=
      Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_refl _) h)
    rw [residual, hg, Nat.div_self (Nat.pos_of_ne_zero hb)]
  · intro h
    have he := residual_mul_gcd b κ
    rw [h, one_mul] at he
    have hd := Nat.gcd_dvd_right b (C κ)
    rw [he] at hd
    exact hd

/-- Subtraction of exponents is truncated at zero. -/
theorem factorization_residual (hb : b ≠ 0) (hκ : ∀ p ∈ κ.support, Nat.Prime p) :
    (residual b κ).factorization = b.factorization - κ := by
  rw [residual, Nat.factorization_div (Nat.gcd_dvd_left b (C κ)),
    Nat.factorization_gcd hb (C_ne_zero hκ), factorization_C hκ]
  apply Finsupp.ext
  intro p
  simp only [Finsupp.tsub_apply, Finsupp.inf_apply]
  change b.factorization p - min (b.factorization p) (κ p) = b.factorization p - κ p
  omega

/-- Exact product of the missing prime powers. -/
theorem residual_eq_prod (hb : b ≠ 0) (hκ : ∀ p ∈ κ.support, Nat.Prime p) :
    b / Nat.gcd b (C κ) = (b.factorization - κ).prod (· ^ ·) := by
  have he := Nat.prod_factorization_pow_eq_self (residual_ne_zero hb κ)
  rw [factorization_residual hb hκ] at he
  exact he.symm

theorem prime_dvd_residual_iff (hb : b ≠ 0) (hκ : ∀ p ∈ κ.support, Nat.Prime p)
    (hp : p.Prime) : p ∣ residual b κ ↔ κ p < b.factorization p := by
  rw [hp.dvd_iff_one_le_factorization (residual_ne_zero hb κ),
    factorization_residual hb hκ, Finsupp.tsub_apply]
  omega

/-- On failure the least prime divisor of the residual witnesses the shortfall. -/
theorem not_GIGA_GP_iff (hb : b ≠ 0) (hκ : ∀ p ∈ κ.support, Nat.Prime p) :
    ¬ GIGA_GP b κ ↔
      (residual b κ).minFac.Prime ∧
        κ (residual b κ).minFac < b.factorization (residual b κ).minFac := by
  constructor
  · intro h
    have hr : residual b κ ≠ 1 := fun he => h ((GIGA_GP_iff_residual_eq_one hb).mpr he)
    have hp := Nat.minFac_prime hr
    exact ⟨hp, (prime_dvd_residual_iff hb hκ hp).mp (Nat.minFac_dvd _)⟩
  · rintro ⟨hp, hlt⟩ h
    exact (not_lt_of_ge ((GIGA_GP_iff hb hκ).mp h _ hp)) hlt

end

end GPArithmetic
