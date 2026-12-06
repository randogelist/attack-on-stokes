import Intermediate.ConcreteCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! E10: the cubic denominators nest, so a single denominator clears
each concrete prefix. No other edge or bridge is imported. -/
namespace IrrationalityOperator.Intermediate

/-- The factorization a^3+1=(a^2-a+1)(a+1) gives the next denominator. -/
theorem E10_ternary_denominator_step (n : ℕ) :
    ternaryDenominator (n + 1) =
      ternaryFactor n * ternaryDenominator n := by
  have hcube : (2 : ℤ)^(3^(n + 1)) = ((2 : ℤ)^(3^n))^3 := by
    rw [pow_succ (3 : ℕ) n, pow_mul]
  simp only [ternaryDenominator, ternaryFactor, hcube]
  ring

theorem E10_ternary_denominator_pos (n : ℕ) :
    0 < ternaryDenominator n := by
  unfold ternaryDenominator
  positivity

theorem E10_ternary_denominator_cast (n : ℕ) :
    (ternaryDenominator n : ℝ) = (2 : ℝ)^(3^n) + 1 := by
  simp [ternaryDenominator]

theorem E10_ternary_factor_cast (n : ℕ) :
    (ternaryFactor n : ℝ) =
      ((2 : ℝ)^(3^n))^2 - (2 : ℝ)^(3^n) + 1 := by
  simp [ternaryFactor]

theorem E10_ternary_base_ge_two (n : ℕ) :
    (2 : ℝ) ≤ (2 : ℝ)^(3^n) := by
  have hexp : 1 ≤ 3^n := Nat.succ_le_iff.mpr (by positivity)
  have hpow : (1 : ℝ) ≤ (2 : ℝ)^(3^n - 1) := one_le_pow₀ (by norm_num)
  calc
    (2 : ℝ) = 1 * 2 := by norm_num
    _ ≤ (2 : ℝ)^(3^n - 1) * 2 :=
      mul_le_mul_of_nonneg_right hpow (by norm_num)
    _ = (2 : ℝ)^(3^n) := by
      rw [← pow_succ, Nat.sub_add_cancel hexp]

theorem E10_ternary_term_eq (n : ℕ) :
    seriesTerm (fun _ : ℕ => 1) (lacunaryB 2 3 1 1) n =
      (1 : ℝ) / (ternaryDenominator n : ℝ) := by
  rw [E10_ternary_denominator_cast]
  simp [seriesTerm, lacunaryB]

/-- The integer numerator recurrence represents the complete prefix through n. -/
theorem E10_ternary_prefix_clearing (n : ℕ) :
    (ternaryDenominator n : ℝ) *
        partialSum (fun _ : ℕ => 1) (lacunaryB 2 3 1 1) (n + 1) =
      (ternaryNumerator n : ℝ) := by
  induction n with
  | zero =>
    norm_num [ternaryDenominator, ternaryNumerator, partialSum,
      seriesTerm, lacunaryB]
  | succ n ih =>
    have hden : (ternaryDenominator (n + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (E10_ternary_denominator_pos (n + 1)))
    have hstep : (ternaryDenominator (n + 1) : ℝ) =
        (ternaryFactor n : ℝ) * (ternaryDenominator n : ℝ) := by
      exact_mod_cast E10_ternary_denominator_step n
    have hunit : (ternaryDenominator (n + 1) : ℝ) *
        ((1 : ℝ) / (ternaryDenominator (n + 1) : ℝ)) = 1 := by
      field_simp [hden]
    rw [partialSum, E10_ternary_term_eq, mul_add, hunit,
      hstep, mul_assoc, ih]
    simp only [ternaryNumerator, Int.cast_add, Int.cast_mul, Int.cast_one]

end IrrationalityOperator.Intermediate
