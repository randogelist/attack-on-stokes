import Zeta7Spine.PolynomialLattice
import Zeta7Spine.QuadraticDecay

/-!
# B01: quadratic decay meets the integer-polynomial lattice

This bridge composes the separately published polynomial-lattice and
quadratic-decay edges. Its finite endpoint excludes a specified rational
fraction once a positive integer-polynomial value passes the explicit
logarithmic threshold. Its cofinal endpoint proves irrationality from an
explicitly supplied family of such polynomial values.

This module constructs no polynomial family for zeta(7) or any other target.
It introduces no research axiom or omitted proof. Prepared source and static
inspection only; no assistant-local Lean, Lake, kernel execution, or
numerical evaluation has been performed.

Intended environment: Lean 4.33.0 and Mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace Zeta7Spine.PolynomialBridge

/-- A positive polynomial value with quadratic decay excludes a specified
rational fraction after the explicit logarithmic threshold. The numerator
and denominator need not be coprime. -/
theorem ne_fraction_of_quadratic_decay
    (x : ℝ) (p : ℤ[X]) (a b : ℤ) (k : ℕ) (c : ℝ)
    (hb : 0 < b) (hk : 0 < k) (hdegree : p.natDegree ≤ k)
    (hpos : 0 < PolynomialLattice.realEval p x)
    (hupper : PolynomialLattice.realEval p x ≤
      Real.exp (-(c * (k : ℝ) ^ 2)))
    (hlarge : Real.log (b : ℝ) < c * (k : ℝ)) :
    x ≠ (a : ℝ) / (b : ℝ) := by
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  apply PolynomialLattice.ne_fraction_of_small_polynomial x p a b k
    hb hdegree hpos.ne'
  calc
    |PolynomialLattice.realEval p x| * (b : ℝ) ^ k =
        PolynomialLattice.realEval p x * (b : ℝ) ^ k := by
      rw [abs_of_pos hpos]
    _ ≤ Real.exp (-(c * (k : ℝ) ^ 2)) * (b : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hupper (pow_nonneg hbR.le k)
    _ < 1 := by
      simpa only [mul_comm] using
        QuadraticDecay.pow_mul_exp_neg_sq_lt_one (b : ℝ) c k hbR hk hlarge

/-- Cofinal positive values of integer polynomials with quadratic decay
eventually beat the rational lattice spacing for every fixed denominator.
The polynomial family is an explicit hypothesis, not a construction here. -/
theorem irrational_of_cofinal_quadratic_decay (x c : ℝ) (hc : 0 < c)
    (H : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∃ p : ℤ[X],
      p.natDegree ≤ k ∧ 0 < PolynomialLattice.realEval p x ∧
        PolynomialLattice.realEval p x ≤ Real.exp (-(c * (k : ℝ) ^ 2))) :
    Irrational x := by
  apply PolynomialLattice.irrational_of_small_polynomials x
  intro b hb
  obtain ⟨N, hN⟩ := QuadraticDecay.quadratic_decay_threshold c hc b hb
  obtain ⟨k, hk, p, hdegree, hpos, hupper⟩ := H N
  exact ⟨k, p, hdegree, hpos.ne',
    hN k hk (PolynomialLattice.realEval p x) hpos hupper⟩

end Zeta7Spine.PolynomialBridge
