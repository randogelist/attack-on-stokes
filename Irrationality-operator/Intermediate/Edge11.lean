import Intermediate.CubicFamilyCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! E11: for every natural base b >= 2, cubic denominators nest,
and the integer numerator recurrence clears each prefix.
No other edge or bridge is imported. -/
namespace IrrationalityOperator.Intermediate

/-- The factorization a^3+1=(a^2-a+1)(a+1) gives the next denominator. -/
theorem E11_cubic_denominator_step (b n : ℕ) :
    cubicDenominator b (n + 1) =
      cubicFactor b n * cubicDenominator b n := by
  have hcube : (b : ℤ)^(3^(n + 1)) = ((b : ℤ)^(3^n))^3 := by
    rw [pow_succ (3 : ℕ) n, pow_mul]
  simp only [cubicDenominator, cubicFactor, hcube]
  ring

theorem E11_cubic_denominator_pos (b n : ℕ) (hb : 2 ≤ b) :
    0 < cubicDenominator b n := by
  unfold cubicDenominator
  positivity

theorem E11_cubic_denominator_cast (b n : ℕ) :
    (cubicDenominator b n : ℝ) = (b : ℝ)^(3^n) + 1 := by
  simp [cubicDenominator]

theorem E11_cubic_factor_cast (b n : ℕ) :
    (cubicFactor b n : ℝ) =
      ((b : ℝ)^(3^n))^2 - (b : ℝ)^(3^n) + 1 := by
  simp [cubicFactor]

theorem E11_cubic_base_ge_two (b n : ℕ) (hb : 2 ≤ b) :
    (2 : ℝ) ≤ (b : ℝ)^(3^n) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := le_trans (by norm_num) hbR
  have hexp : 1 ≤ 3^n := Nat.succ_le_iff.mpr (by positivity)
  have hpow : (1 : ℝ) ≤ (b : ℝ)^(3^n - 1) := one_le_pow₀ hb1
  calc
    (2 : ℝ) ≤ (b : ℝ) := hbR
    _ = 1 * (b : ℝ) := by simp
    _ ≤ (b : ℝ)^(3^n - 1) * (b : ℝ) :=
      mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg b)
    _ = (b : ℝ)^(3^n) := by
      rw [← pow_succ, Nat.sub_add_cancel hexp]

theorem E11_cubic_term_eq (b n : ℕ) :
    seriesTerm (fun _ : ℕ => 1) (lacunaryB b 3 1 1) n =
      (1 : ℝ) / (cubicDenominator b n : ℝ) := by
  rw [E11_cubic_denominator_cast]
  simp [seriesTerm, lacunaryB]

/-- The integer numerator recurrence represents the complete prefix through n. -/
theorem E11_cubic_prefix_clearing (b n : ℕ) (hb : 2 ≤ b) :
    (cubicDenominator b n : ℝ) *
        partialSum (fun _ : ℕ => 1) (lacunaryB b 3 1 1) (n + 1) =
      (cubicNumerator b n : ℝ) := by
  induction n with
  | zero =>
    have hden : (cubicDenominator b 0 : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (E11_cubic_denominator_pos b 0 hb))
    simp only [partialSum, zero_add, cubicNumerator, Int.cast_one]
    rw [E11_cubic_term_eq]
    field_simp [hden]
  | succ n ih =>
    have hden : (cubicDenominator b (n + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (E11_cubic_denominator_pos b (n + 1) hb))
    have hstep : (cubicDenominator b (n + 1) : ℝ) =
        (cubicFactor b n : ℝ) * (cubicDenominator b n : ℝ) := by
      exact_mod_cast E11_cubic_denominator_step b n
    have hunit : (cubicDenominator b (n + 1) : ℝ) *
        ((1 : ℝ) / (cubicDenominator b (n + 1) : ℝ)) = 1 := by
      field_simp [hden]
    rw [partialSum, E11_cubic_term_eq, mul_add, hunit,
      hstep, mul_assoc, ih]
    simp only [cubicNumerator, Int.cast_add, Int.cast_mul, Int.cast_one]

end IrrationalityOperator.Intermediate
