import Zeta7Native.DenominatorClearing_uncompiled
import Zeta7Native.CoefficientClearing_uncompiled
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Real.Irrational
import Lean.Elab.Tactic.NormCast
import Mathlib.Tactic.ByContra
import Mathlib.Data.Int.Cast.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Integer-polynomial rational lattice

An independent arithmetic edge for the zeta-seven spine. This module imports the native arithmetic kernel and Mathlib interfaces.
The rational denominator-clearing proof is delegated to the core kernel. It contains no zeta-specific construction or research assumption.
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

/-- Reconstruct a Mathlib integer polynomial by native coefficient Horner data. -/
private def listPolynomial : Zeta7Native.IntPolynomial → ℤ[X]
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * listPolynomial cs

private theorem listPolynomial_coeff (cs : Zeta7Native.IntPolynomial) (i : ℕ) :
    (listPolynomial cs).coeff i = Zeta7Native.coefficient cs i := by
  induction cs generalizing i with
  | nil => simp [listPolynomial, Zeta7Native.coefficient]
  | cons c cs ih =>
      cases i with
      | zero =>
          simp [listPolynomial, Polynomial.coeff_add, Polynomial.coeff_C,
            Polynomial.coeff_X_mul_zero, Zeta7Native.coefficient]
      | succ i =>
          simp [listPolynomial, Polynomial.coeff_add, Polynomial.coeff_C,
            Polynomial.coeff_X_mul, Zeta7Native.coefficient, ih]

private theorem listPolynomial_window (p : ℤ[X]) (k : ℕ)
    (hp : p.natDegree ≤ k) :
    listPolynomial (Zeta7Native.coefficientWindow (k + 1) p.coeff) = p := by
  apply Polynomial.ext
  intro i
  rw [listPolynomial_coeff, Zeta7Native.coefficient_window]
  by_cases hi : i < k + 1
  · rw [if_pos hi]
  · rw [if_neg hi]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt hp (Nat.lt_of_succ_le (Nat.le_of_not_gt hi)))).symm

private theorem evalIntegerRat_cast_real (cs : Zeta7Native.IntPolynomial) (r : ℚ) :
    (Zeta7Native.evalIntegerRat cs r : ℝ) =
      (listPolynomial cs).eval₂ (Int.castRingHom ℝ) (r : ℝ) := by
  induction cs with
  | nil => simp [Zeta7Native.evalIntegerRat_nil, listPolynomial]
  | cons c cs ih =>
      simp [Zeta7Native.evalIntegerRat_cons, listPolynomial, ih,
        Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]

/-- A degree bound clears every denominator in evaluation at a rational.
The nonzero-denominator branch is the native list Horner identity. The
zero-denominator cases retain the exact original Lean division convention. -/
theorem scaled_eval_is_integer {p : ℤ[X]} (a b : ℤ) {k : ℕ}
    (hp : p.natDegree ≤ k) :
    ∃ z : ℤ,
      p.eval₂ (Int.castRingHom ℝ) ((a : ℝ) / (b : ℝ)) * (b : ℝ) ^ k = (z : ℝ) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨p.coeff 0, by simp⟩
    exact ⟨0, by simp [hk.ne']⟩
  let cs := Zeta7Native.coefficientWindow (k + 1) p.coeff
  have hlength : cs.length ≤ k + 1 := by
    simp [cs, Zeta7Native.coefficientWindow_length]
  have hpoly : listPolynomial cs = p := listPolynomial_window p k hp
  have hcore := Zeta7Native.scaledEval_eq_rational cs a b k hb hlength
  refine ⟨Zeta7Native.scaledEval cs a b k, ?_⟩
  have hcast := congrArg (fun r : ℚ => (r : ℝ)) hcore
  have heval := evalIntegerRat_cast_real cs ((a : ℚ) / (b : ℚ))
  rw [hpoly, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast] at heval
  simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, heval] using hcast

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
