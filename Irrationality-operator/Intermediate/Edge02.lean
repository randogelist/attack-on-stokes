import Intermediate.Core
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! E02: independent denominator clearing and rational prefix readout. -/
namespace IrrationalityOperator.Intermediate

theorem denominator_pos (B : ℕ → ℕ) (hB : ∀ n, 0 < B n)
    (n : ℕ) : 0 < denominator B n := by
  induction n with
  | zero => simp [denominator]
  | succ n ih => exact Nat.mul_pos ih (hB n)

theorem E02_exact_denominator_clearing (A B : ℕ → ℕ)
    (hB : ∀ n, 0 < B n) (n : ℕ) :
    (denominator B n : ℝ) * partialSum A B n = (numerator A B n : ℝ) := by
  induction n with
  | zero => simp [denominator, numerator, partialSum]
  | succ n ih =>
    have hn : (B n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hB n))
    simp only [denominator, numerator, partialSum, seriesTerm,
      Nat.cast_mul, Nat.cast_add]
    calc
      _ = (B n : ℝ) * ((denominator B n : ℝ) * partialSum A B n) +
          (A n : ℝ) * (denominator B n : ℝ) := by
            field_simp [hn] <;> ring
      _ = _ := by rw [ih]; ring

theorem E02_scaled_tail_to_integer_forms (A B : ℕ → ℕ) (x : ℝ)
    (hB : ∀ n, 0 < B n)
    (ht : TailAdmission A B x) : SmallIntegerForms x := by
  intro ε hε
  obtain ⟨n, hp, hs⟩ := ht ε hε
  refine ⟨(numerator A B n : ℤ), (denominator B n : ℤ), ?_⟩
  have hd : 0 < (denominator B n : ℝ) := by
    exact_mod_cast (denominator_pos B hB n)
  have heq : (((denominator B n : ℤ) : ℝ) * x -
      ((numerator A B n : ℤ) : ℝ)) =
      (denominator B n : ℝ) * (x - partialSum A B n) := by
    simp only [Int.cast_natCast]
    rw [mul_sub, E02_exact_denominator_clearing A B hB n]
  rw [heq]
  exact ⟨mul_pos hd hp, hs⟩

theorem E02_exact_prefix_rational (A B : ℕ → ℕ) (x : ℝ)
    (hB : ∀ n, 0 < B n)
    (hp : ExactPrefix A B x) : ¬ Irrational x := by
  obtain ⟨n, hn⟩ := hp
  have hdR : (denominator B n : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (denominator_pos B hB n))
  have hdZ : (denominator B n : ℤ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (denominator_pos B hB n))
  have heq : x = (numerator A B n : ℝ) / (denominator B n : ℝ) := by
    apply (eq_div_iff_mul_eq hdR).2
    rw [hn, mul_comm, E02_exact_denominator_clearing A B hB n]
  intro hi
  have hne := (irrational_iff_ne_rational x).mp hi
    (numerator A B n : ℤ) (denominator B n : ℤ) hdZ
  exact hne (by simpa only [Int.cast_natCast] using heq)

end IrrationalityOperator.Intermediate
