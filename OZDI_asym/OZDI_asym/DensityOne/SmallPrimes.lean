import OZDI_asym.DensityOne.PatternGrowth
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A polynomial cutoff providing one prime per coordinate of a square pattern. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith only [h]

private theorem polynomial_prime_inequality {x : ℝ} (hx : 2 ≤ x) :
    (x - 1) ^ 2 * Real.log (x ^ 6) ≤
      x ^ 6 * Real.log 2 - Real.log (x ^ 6 + 1) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx2 : 4 ≤ x ^ 2 := by nlinarith only [hx, sq_nonneg (x - 2)]
  have hx6 : 2 ≤ x ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 6
    linarith only [h]
  have hplus : Real.log (x ^ 6 + 1) ≤ 2 * Real.log (x ^ 6) := by
    have h : x ^ 6 + 1 ≤ (x ^ 6) ^ 2 := by
      nlinarith only [hx6, sq_nonneg (x ^ 6 - 1)]
    have hl := Real.log_le_log (by positivity) h
    rw [Real.log_pow (x ^ 6) 2, Nat.cast_ofNat] at hl
    exact hl
  have hlog : 6 * Real.log x ≤ x ^ 4 / 2 := by
    nlinarith only [hx2, sq_nonneg (x - 2), sq_nonneg (x ^ 2 - 2),
      Real.log_le_sub_one_of_pos hx0]
  apply le_sub_iff_add_le.mpr
  calc
    _ ≤ ((x - 1) ^ 2 + 2) * Real.log (x ^ 6) := by
      rw [add_mul]
      exact add_le_add le_rfl hplus
    _ ≤ x ^ 2 * Real.log (x ^ 6) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hx])
        (Real.log_nonneg (by linarith only [hx6]))
    _ = x ^ 2 * (6 * Real.log x) := by rw [Real.log_pow, Nat.cast_ofNat]
    _ ≤ x ^ 2 * (x ^ 4 / 2) := mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
    _ = x ^ 6 * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left half_le_log_two (by positivity)

/-- This holds even for the first, one-coordinate square. -/
theorem smallPrimeCount (t : ℕ) :
    (t + 1) ^ 2 ≤ Nat.primeCounting ((t + 2) ^ 6) := by
  have hx : (2 : ℝ) ≤ (t : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) t]
  have hx6 : (1 : ℝ) < ((t : ℝ) + 2) ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 6
    linarith only [h]
  suffices h : (((t + 1) ^ 2 : ℕ) : ℝ) ≤ (Nat.primeCounting ((t + 2) ^ 6) : ℝ) by
    exact Nat.cast_le.mp h
  refine le_trans ?_ (Chebyshev.pi_ge ((t + 2) ^ 6))
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [le_div_iff₀ (Real.log_pos hx6)]
  have h := polynomial_prime_inequality hx
  rw [show (t : ℝ) + 2 - 1 = (t : ℝ) + 1 by ring] at h
  exact h

theorem smallPrimes_card (t : ℕ) :
    (t + 1) ^ 2 ≤ (Nat.primesLE ((t + 2) ^ 6)).card := by
  rw [Nat.primesLE_card_eq_primeCounting]
  exact smallPrimeCount t

/-- An increasing list, fixed before choosing any polynomial. -/
def patternPrime (t : ℕ) : Fin ((t + 1) ^ 2) ↪o ℕ :=
  (Nat.primesLE ((t + 2) ^ 6)).orderEmbOfCardLe (smallPrimes_card t)

theorem patternPrime_spec (t : ℕ) (j : Fin ((t + 1) ^ 2)) :
    (patternPrime t j).Prime ∧ patternPrime t j ≤ (t + 2) ^ 6 := by
  have h := (Nat.primesLE ((t + 2) ^ 6)).orderEmbOfCardLe_mem (smallPrimes_card t) j
  exact ⟨Nat.prime_of_mem_primesLE h, Nat.le_of_mem_primesLE h⟩

theorem shell_prime_power_bound :
    ∀ᶠ i : ℕ in atTop, ∀ p : ℕ, p ≤ (shellDegree i + 2) ^ 6 →
      p ^ shellDegree i ≤ shellSize i := by
  filter_upwards [shellDegree_bound] with i hi
  intro p hp
  have h1 : 1 ≤ (shellDegree i + 2) ^ 6 := one_le_pow₀ (by omega)
  exact (Nat.pow_le_pow_left hp (shellDegree i)).trans
    ((pow_le_pow_right₀ h1 (Nat.le_succ (shellDegree i))).trans hi)

theorem shell_small_primes :
    ∀ᶠ i : ℕ in atTop, ∃ q : Fin ((shellDegree i + 1) ^ 2) → ℕ,
      StrictMono q ∧ ∀ j, (q j).Prime ∧ q j ≤ (shellDegree i + 2) ^ 6 ∧
        q j ^ shellDegree i ≤ shellSize i := by
  filter_upwards [shell_prime_power_bound] with i hi
  refine ⟨patternPrime (shellDegree i), (patternPrime (shellDegree i)).strictMono, ?_⟩
  intro j
  obtain ⟨hprime, hle⟩ := patternPrime_spec (shellDegree i) j
  exact ⟨hprime, hle, hi _ hle⟩

end Secondgen.Admission.OZDIAsym.DensityOne

end
