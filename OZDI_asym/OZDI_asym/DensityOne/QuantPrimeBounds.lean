import OZDI_asym.DensityOne.MonoDegree
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Entry bounds for prime differentiation

At the multiplicative identity each jet has coefficient zero or one.
This gives a dimension-independent bound for the corresponding coefficient
of every monomial. Away from the identity, the logarithmic factor costs
at most the factorial of the derivative order after division by the atom.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

theorem jet_unit_bound (j : Index) : ‖jetAF j 1‖ ≤ 1 := by
  change ‖jetAF j (0 + 1)‖ ≤ 1
  rw [jetAF_succ, Complex.norm_real, Real.norm_eq_abs]
  simp only [GP.weight, GP.feature, Nat.cast_zero, zero_add, one_pow, div_one,
    Real.log_one, neg_zero, one_mul, abs_pow, abs_zero]
  exact pow_le_one₀ le_rfl zero_le_one

private theorem unit_empty_word : ‖coefficients (colTest 0) 1‖ ≤ 1 := by
  change ‖coefficients 1 1‖ ≤ 1
  simp [coefficients, ArithmeticFunction.one_apply]

private theorem unit_letter {t : ℕ} {e : Index →₀ ℕ} (he : e ∈ letters t) :
    ‖coefficients (colTest e) 1‖ ≤ 1 := by
  rw [letters] at he
  rcases Finset.mem_insert.mp he with hz | hi
  · subst e
    exact unit_empty_word
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  change ‖coefficients (MvPolynomial.X j) 1‖ ≤ 1
  rw [coefficients, MvPolynomial.aeval_X]
  exact jet_unit_bound j

private theorem unit_word {t m : ℕ} {e : Index →₀ ℕ} (he : e ∈ wordExps t m) :
    ‖coefficients (colTest e) 1‖ ≤ 1 := by
  induction m generalizing e with
  | zero =>
    simp only [wordExps, Finset.mem_singleton] at he
    subst e
    exact unit_empty_word
  | succ m ih =>
    rw [wordExps] at he
    obtain ⟨⟨d, f⟩, hdf, heq⟩ := Finset.mem_image.mp he
    obtain ⟨hd, hf⟩ := Finset.mem_product.mp hdf
    have he' : d + f = e := heq
    have hmul : colTest (d + f) = colTest d * colTest f := by
      unfold colTest
      rw [MvPolynomial.monomial_mul, one_mul]
    rw [← he', hmul, coefficients, map_mul, ArithmeticFunction.mul_apply_one, norm_mul]
    exact (mul_le_mul (ih hd) (unit_letter hf) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)

theorem mono_unit_bound {t : ℕ} (j : ℕ) (hj : j ∈ monoCols t) :
    ‖coefficients (monoBasis j) 1‖ ≤ 1 :=
  unit_word (t := t) (m := t) (monoExp_mem hj)

theorem jet_point_bound {t : ℕ} (j : Index) (hj : j ∈ grid t) (n : ℕ) :
    ‖jetAF j n‖ ≤ (t.factorial : ℝ) := by
  rw [grid] at hj
  have ht : j.2 ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hj).2)
  cases n with
  | zero =>
    rw [ArithmeticFunction.map_zero, norm_zero]
    exact Nat.cast_nonneg _
  | succ l =>
    let x := (l : ℝ) + 1
    have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg l)
    have hp : 0 < x := zero_lt_one.trans_le hx
    have hl := Real.log_nonneg hx
    have hf : 0 < (j.2.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h := Real.pow_div_factorial_le_exp (x := Real.log x) hl j.2
    rw [Real.exp_log hp] at h
    change ‖jetAF j (l + 1)‖ ≤ (t.factorial : ℝ)
    rw [jetAF_succ, Complex.norm_real, Real.norm_eq_abs]
    change |(1 / x ^ 3) * ((-Real.log x) ^ j.2 / x ^ (2 * j.1))| ≤ (t.factorial : ℝ)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 / x ^ 3 by positivity), abs_div,
      abs_pow, abs_neg, abs_of_nonneg hl, abs_of_nonneg (pow_nonneg hp.le (2 * j.1))]
    calc
      _ ≤ (1 / x ^ 3) * (Real.log x) ^ j.2 :=
        mul_le_mul_of_nonneg_left (div_le_self (pow_nonneg hl _) (one_le_pow₀ hx))
          (by positivity)
      _ ≤ (1 / x ^ 3) * (x * (j.2.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hf).mp h) (by positivity)
      _ = point l * (j.2.factorial : ℝ) := by
        change _ = (1 / x ^ 2) * (j.2.factorial : ℝ)
        field_simp [hp.ne'] <;> ring
      _ ≤ (j.2.factorial : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) (point_mem l).2
      _ ≤ _ := Nat.cast_le.mpr (Nat.factorial_le ht)

theorem factorization_bound {s p n : ℕ} (hn : n ≤ s) :
    ‖(n.factorization p : ℂ)‖ ≤ (s : ℝ) := by
  rw [Complex.norm_natCast]
  apply Nat.cast_le.mpr
  by_cases hz : n = 0
  · simp [hz]
  · exact (Nat.factorization_lt p hz).le.trans hn

end Secondgen.Admission.OZDIAsym.DensityOne

end
