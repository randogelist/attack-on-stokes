import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.NumberTheory.Real.Irrational
import Lean.Elab.Tactic.NormCast
import Mathlib.Tactic.ByContra
import Mathlib.Data.Int.Cast.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Integer-polynomial rational lattice

An independent arithmetic edge for the zeta-seven spine. This module imports
only Mathlib and contains no zeta-specific construction or research assumption.
It proves denominator clearing, the resulting finite rationality floor, and
the generic irrationality receiver for sufficiently small nonzero values of
integer polynomials.

Prepared and inspected statically. No assistant-local Lean, Lake, kernel
execution, or numerical evaluation has been performed. Intended environment:
Lean 4.33.0 and Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

`scaled_eval_is_integer` adapts the private `is_integer` proof in Mathlib's
`Analysis/Real/Pi/Irrational.lean` at that revision. That proof is Copyright
(c) 2022 Bhavik Mehta, released under the Apache 2.0 license. Its arithmetic
argument is independent of pi.
-/

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace Zeta7Spine.PolynomialLattice

/-- Evaluation of an integer polynomial at a real argument. -/
def realEval (p : ℤ[X]) (x : ℝ) : ℝ :=
  p.eval₂ (Int.castRingHom ℝ) x

/-- A degree bound clears every denominator in evaluation at a rational.
The identity also covers a zero denominator with Lean's division convention. -/
theorem scaled_eval_is_integer {p : ℤ[X]} (a b : ℤ) {k : ℕ}
    (hp : p.natDegree ≤ k) :
    ∃ z : ℤ,
      p.eval₂ (Int.castRingHom ℝ) ((a : ℝ) / (b : ℝ)) * (b : ℝ) ^ k = (z : ℝ) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨p.coeff 0, by simp⟩
    exact ⟨0, by simp [hk.ne']⟩
  refine ⟨∑ i ∈ p.support, p.coeff i * a ^ i * b ^ (k - i), ?_⟩
  conv => lhs; rw [← sum_monomial_eq p]
  rw [eval₂_sum, sum, Finset.sum_mul, Int.cast_sum]
  simp only [eval₂_monomial, eq_intCast, div_pow, Int.cast_mul, Int.cast_pow]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have ik := (le_natDegree_of_mem_supp i hi).trans hp
  rw [mul_assoc, div_mul_comm, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_pow,
    ← pow_sub_mul_pow b ik, ← Int.cast_div_charZero,
    Int.mul_ediv_cancel _ (pow_ne_zero _ hb),
    ← mul_assoc, mul_right_comm, ← Int.cast_pow]
  exact dvd_mul_left _ _

/-- A nonzero integer-polynomial value at a rational with positive
denominator is bounded below by the corresponding lattice spacing. -/
theorem rational_polynomial_floor (p : ℤ[X]) (a b : ℤ) (k : ℕ)
    (hb : 0 < b) (hdegree : p.natDegree ≤ k)
    (hne : realEval p ((a : ℝ) / (b : ℝ)) ≠ 0) :
    1 ≤ |realEval p ((a : ℝ) / (b : ℝ))| * (b : ℝ) ^ k := by
  obtain ⟨z, hz⟩ := scaled_eval_is_integer a b hdegree
  change realEval p ((a : ℝ) / (b : ℝ)) * (b : ℝ) ^ k = (z : ℝ) at hz
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hz0 : z ≠ 0 := by
    intro hzero
    have hmul : realEval p ((a : ℝ) / (b : ℝ)) * (b : ℝ) ^ k = 0 := by
      simpa only [hzero, Int.cast_zero] using hz
    exact (mul_ne_zero hne (pow_ne_zero k hbR.ne')) hmul
  have hNat : 1 ≤ z.natAbs := Nat.one_le_of_lt (Int.natAbs_pos.mpr hz0)
  have hReal : (1 : ℝ) ≤ (z.natAbs : ℝ) := by exact_mod_cast hNat
  rw [Nat.cast_natAbs, Int.cast_abs, ← hz, abs_mul,
    abs_of_nonneg (pow_nonneg hbR.le k)] at hReal
  exact hReal

/-- One finite small nonzero polynomial value excludes a rational fraction.
The representation need not be reduced. -/
theorem ne_fraction_of_small_polynomial (x : ℝ) (p : ℤ[X])
    (a b : ℤ) (k : ℕ) (hb : 0 < b) (hdegree : p.natDegree ≤ k)
    (hne : realEval p x ≠ 0)
    (hsmall : |realEval p x| * (b : ℝ) ^ k < 1) :
    x ≠ (a : ℝ) / (b : ℝ) := by
  intro hrep
  rw [hrep] at hne hsmall
  exact (not_lt_of_ge (rational_polynomial_floor p a b k hb hdegree hne)) hsmall

/-- Generic denominator-by-denominator irrationality receiver.
The polynomial and its degree bound may depend on the denominator. -/
theorem irrational_of_small_polynomials (x : ℝ)
    (H : ∀ b : ℕ, 0 < b → ∃ k : ℕ, ∃ p : ℤ[X],
      p.natDegree ≤ k ∧ realEval p x ≠ 0 ∧
        |realEval p x| * (b : ℝ) ^ k < 1) :
    Irrational x := by
  classical
  by_contra hn
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hn
  obtain ⟨k, p, hdegree, hne, hsmall⟩ := H r.den r.pos
  have hb : (0 : ℤ) < (r.den : ℤ) := by exact_mod_cast r.pos
  have hrep : x = (r.num : ℝ) / ((r.den : ℤ) : ℝ) := by
    simpa only [Rat.cast_def, Int.cast_natCast] using hr
  have hsmall' : |realEval p x| * ((r.den : ℤ) : ℝ) ^ k < 1 := by
    simpa only [Int.cast_natCast] using hsmall
  exact ne_fraction_of_small_polynomial x p r.num (r.den : ℤ) k
    hb hdegree hne hsmall' hrep

end Zeta7Spine.PolynomialLattice
