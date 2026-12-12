import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The integer obstruction for the fixed 6n determinant

The degree and the two real inequalities need only hold eventually.
No estimate on coefficient heights is used.
-/

open Filter

namespace KTheta6N

/-- Clearing a denominator to any power at least the degree gives an integer.
The identity is stated with a cross product so the coefficient calculation
itself needs no nonzero-denominator hypothesis. -/
theorem integer_scaled_eval₂ (P : Polynomial ℤ) {D : ℕ} (hP : P.natDegree ≤ D)
    {x : ℝ} (a : ℤ) (b : ℕ) (hx : (b : ℝ) * x = (a : ℝ)) :
    ∃ z : ℤ, (b : ℝ) ^ D * P.eval₂ (Int.castRingHom ℝ) x = (z : ℝ) := by
  refine ⟨∑ j ∈ P.support, P.coeff j * a ^ j * (b : ℤ) ^ (D - j), ?_⟩
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjD : j ≤ D := (Polynomial.le_natDegree_of_mem_supp j hj).trans hP
  have hb : (b : ℝ) ^ D = (b : ℝ) ^ (D - j) * (b : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjD]
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [hb, ← hx, mul_pow]
  have reorder (t u c v : ℝ) : (t * u) * (c * v) = c * (u * v) * t := by
    rw [mul_assoc t u, mul_comm t, mul_left_comm u c v]
  exact reorder ((b : ℝ) ^ (D - j)) ((b : ℝ) ^ j) (P.coeff j : ℝ) (x ^ j)

private theorem scale_mul_exp_le_one {n b : ℕ} (hb : 0 < (b : ℝ))
    (hn : 6 * Real.log (b : ℝ) ≤ (n : ℝ)) :
    (b : ℝ) ^ (6 * n) * Real.exp (-((n : ℝ) ^ 2)) ≤ 1 := by
  have hscale : (b : ℝ) ^ (6 * n) =
      Real.exp (((6 * n : ℕ) : ℝ) * Real.log (b : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hb]
  rw [hscale, ← Real.exp_add, Real.exp_le_one_iff, ← sub_eq_add_neg, sub_nonpos,
    Nat.cast_mul, Nat.cast_ofNat, sq, mul_right_comm]
  exact mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n)

/-- If integer polynomials of degree at most six times the index eventually
take values strictly between zero and `exp (-n²)` at x, then x is irrational. -/
theorem irrational_of_small_integer_polynomials {x : ℝ} (Q : ℕ → Polynomial ℤ)
    (hQ : ∀ᶠ n : ℕ in atTop, (Q n).natDegree ≤ 6 * n ∧
      0 < (Q n).eval₂ (Int.castRingHom ℝ) x ∧
      (Q n).eval₂ (Int.castRingHom ℝ) x < Real.exp (-((n : ℝ) ^ 2))) :
    Irrational x := by
  by_contra h
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  have hd : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hx : (q.den : ℝ) * x = (q.num : ℝ) := by
    rw [hq, Rat.cast_def, mul_comm, div_mul_cancel₀ _ hd.ne']
  obtain ⟨N, hN⟩ := exists_nat_ge (6 * Real.log (q.den : ℝ))
  obtain ⟨n, ⟨hdeg, hpos, hlt⟩, hn⟩ := (hQ.and (eventually_ge_atTop N)).exists
  have hcut : 6 * Real.log (q.den : ℝ) ≤ (n : ℝ) :=
    hN.trans (Nat.cast_le.mpr hn)
  obtain ⟨z, hz⟩ := integer_scaled_eval₂ (Q n) hdeg q.num q.den hx
  have hzpos : 0 < (z : ℝ) := by
    rw [← hz]
    exact mul_pos (pow_pos hd _) hpos
  have hzlow : (1 : ℝ) ≤ z := Int.cast_one_le_of_pos (Int.cast_pos.mp hzpos)
  have hzlt : (z : ℝ) < 1 := by
    rw [← hz]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (pow_pos hd _))
      (scale_mul_exp_le_one hd hcut)
  exact (not_lt_of_ge hzlow) hzlt

end KTheta6N
