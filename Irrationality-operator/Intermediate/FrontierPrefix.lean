import Intermediate.Core
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Generic exact prefix arithmetic for nested positive integer denominators.
Only shared definitions and Mathlib are imported. No convergence or
irrationality hypothesis is used. This is a prepared source candidate;
native build evidence is separate from this file. -/

namespace IrrationalityOperator.Intermediate

open BigOperators

/-- The numerator of the complete weighted prefix through index n. -/
def weightedNumerator (f c : ℕ → ℕ) : ℕ → ℕ
  | 0 => c 0
  | n + 1 => f n * weightedNumerator f c n + c (n + 1)

theorem FrontierPrefix_denominator_cast_pos (q : ℕ → ℕ)
    (hq : ∀ n : ℕ, 0 < q n) (n : ℕ) :
    (0 : ℝ) < (q n : ℝ) := by
  exact_mod_cast hq n

/-- Positive nested denominators force every transition factor to be positive. -/
theorem FrontierPrefix_factor_pos (q f : ℕ → ℕ)
    (hq : ∀ n : ℕ, 0 < q n)
    (hstep : ∀ n : ℕ, q (n + 1) = f n * q n) (n : ℕ) :
    0 < f n := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hpos := hq (n + 1)
  rw [hstep n, hz, zero_mul] at hpos
  exact (lt_irrefl 0) hpos

theorem FrontierPrefix_weightedNumerator_pos (f c : ℕ → ℕ)
    (hc : ∀ n : ℕ, 0 < c n) (n : ℕ) :
    0 < weightedNumerator f c n := by
  cases n with
  | zero => exact hc 0
  | succ n =>
    change 0 < f n * weightedNumerator f c n + c (n + 1)
    exact lt_of_lt_of_le (hc (n + 1)) (Nat.le_add_left _ _)

/-- One denominator clears the complete finite weighted prefix. -/
theorem FrontierPrefix_clearing (q f c : ℕ → ℕ)
    (hq : ∀ n : ℕ, 0 < q n)
    (hstep : ∀ n : ℕ, q (n + 1) = f n * q n) (n : ℕ) :
    (q n : ℝ) *
        (∑ j ∈ Finset.range (n + 1), (c j : ℝ) / (q j : ℝ)) =
      (weightedNumerator f c n : ℝ) := by
  induction n with
  | zero =>
    have hden : (q 0 : ℝ) ≠ 0 :=
      ne_of_gt (FrontierPrefix_denominator_cast_pos q hq 0)
    simp only [Nat.zero_add, Finset.sum_range_one, weightedNumerator]
    field_simp [hden]
    <;> ring
  | succ n ih =>
    have hden : (q (n + 1) : ℝ) ≠ 0 :=
      ne_of_gt (FrontierPrefix_denominator_cast_pos q hq (n + 1))
    have hstepR : (q (n + 1) : ℝ) = (f n : ℝ) * (q n : ℝ) := by
      exact_mod_cast hstep n
    have hunit : (q (n + 1) : ℝ) *
        ((c (n + 1) : ℝ) / (q (n + 1) : ℝ)) = (c (n + 1) : ℝ) := by
      field_simp [hden]
      <;> ring
    rw [Finset.sum_range_succ, mul_add, hunit, hstepR, mul_assoc, ih]
    simp only [weightedNumerator, Nat.cast_add, Nat.cast_mul]

theorem FrontierPrefix_fraction_eq (q f c : ℕ → ℕ)
    (hq : ∀ n : ℕ, 0 < q n)
    (hstep : ∀ n : ℕ, q (n + 1) = f n * q n) (n : ℕ) :
    (weightedNumerator f c n : ℝ) / (q n : ℝ) =
      ∑ j ∈ Finset.range (n + 1), (c j : ℝ) / (q j : ℝ) := by
  have hden : (q n : ℝ) ≠ 0 :=
    ne_of_gt (FrontierPrefix_denominator_cast_pos q hq n)
  rw [← FrontierPrefix_clearing q f c hq hstep n]
  field_simp [hden]
  <;> ring

/-- The cleared prefix is explicitly an integer, with no rationality assumption. -/
theorem FrontierPrefix_integer_clearing (q f c : ℕ → ℕ)
    (hq : ∀ n : ℕ, 0 < q n)
    (hstep : ∀ n : ℕ, q (n + 1) = f n * q n) (n : ℕ) :
    (q n : ℝ) *
        (∑ j ∈ Finset.range (n + 1), (c j : ℝ) / (q j : ℝ)) =
      ((weightedNumerator f c n : ℤ) : ℝ) := by
  simpa using FrontierPrefix_clearing q f c hq hstep n

/-- The exact increment between two successive finite prefixes. -/
theorem FrontierPrefix_next_increment (q c : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ Finset.range ((n + 1) + 1), (c j : ℝ) / (q j : ℝ)) -
        (∑ j ∈ Finset.range (n + 1), (c j : ℝ) / (q j : ℝ)) =
      (c (n + 1) : ℝ) / (q (n + 1) : ℝ) := by
  rw [Finset.sum_range_succ]
  ring

/-- Every nonempty finite tail contains its first nonnegative term. -/
theorem FrontierPrefix_first_tail_term_le (q c : ℕ → ℕ) (n m : ℕ) :
    (c (n + 1) : ℝ) / (q (n + 1) : ℝ) ≤
      ∑ j ∈ Finset.range (m + 1),
        (c (n + 1 + j) : ℝ) / (q (n + 1 + j) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem FrontierPrefix_finite_tail_pos (q c : ℕ → ℕ)
    (hq : ∀ n : ℕ, 0 < q n) (hc : ∀ n : ℕ, 0 < c n) (n m : ℕ) :
    0 < ∑ j ∈ Finset.range (m + 1),
      (c (n + 1 + j) : ℝ) / (q (n + 1 + j) : ℝ) := by
  have hfirst : (0 : ℝ) < (c (n + 1) : ℝ) / (q (n + 1) : ℝ) := by
    exact div_pos (by exact_mod_cast hc (n + 1))
      (FrontierPrefix_denominator_cast_pos q hq (n + 1))
  exact hfirst.trans_le (FrontierPrefix_first_tail_term_le q c n m)

/-- A nonnegative multiple of a+1 may be added to the cubic successor
without losing exact denominator divisibility. -/
theorem FrontierPrefix_perturbed_cubic_step (a h : ℕ) (ha : 0 < a) :
    (a^3 + (a + 1) * h) + 1 =
      (a * (a - 1) + 1 + h) * (a + 1) := by
  cases a with
  | zero => norm_num at ha
  | succ a =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring

theorem FrontierPrefix_perturbed_factor_pos (a h : ℕ) :
    0 < a * (a - 1) + 1 + h := by
  positivity

theorem FrontierPrefix_perturbed_factor_ge_three (a h : ℕ) (ha : 2 ≤ a) :
    3 ≤ a * (a - 1) + 1 + h := by
  have hsub : 1 ≤ a - 1 := by
    simpa using Nat.sub_le_sub_right ha 1
  have hmul : 2 ≤ a * (a - 1) := by
    simpa using Nat.mul_le_mul ha hsub
  calc
    3 = 2 + 1 := rfl
    _ ≤ a * (a - 1) + 1 := Nat.add_le_add_right hmul 1
    _ ≤ a * (a - 1) + 1 + h := Nat.le_add_right _ _

end IrrationalityOperator.Intermediate
