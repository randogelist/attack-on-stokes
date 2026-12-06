import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-!
# Integer-polynomial contraction receivers for the actual zeta-seven value

Prepared source, statically inspected only. No assistant-local Lean, Lake,
kernel execution, or numerical evaluation has been performed.

The finite arithmetic lemma clears the denominator of a rational input by
an upper bound for the polynomial degree. The generic receivers then use
nonzero polynomial values that become smaller than the resulting integer
lattice spacing. A quadratic-exponential rate supplies this smallness at
cofinally many indices without any asymptotic automation.

The actual-zeta endpoint is explicitly conditional on its contraction
certificate. This file constructs no such polynomial family for zeta(7),
declares no research axiom, and asserts no unconditional irrationality.

`scaled_eval_is_integer` adapts the private `is_integer` proof in Mathlib's
`Analysis/Real/Pi/Irrational.lean` at
db584cd6d46c92f209a44c0f1c829460d327499d.
That proof is Copyright (c) 2022 Bhavik Mehta, released under the Apache 2.0
license. Its arithmetic argument is independent of pi.
-/

set_option autoImplicit false
noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

namespace ZetaSevenPolynomialContraction

/-- Evaluation of an actual integer polynomial at a real argument. -/
def realEval (p : ℤ[X]) (x : ℝ) : ℝ :=
  p.eval₂ (Int.castRingHom ℝ) x

/-- A degree bound clears every denominator in evaluation at a rational.
No positivity or nonzero-denominator assumption is needed for this identity. -/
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

/-- Finite rationality floor. A nonzero integer-polynomial value at a/b
cannot have absolute value smaller than b^(-k) when its degree is at most k. -/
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

/-- Positive-value version of the same finite denominator floor. -/
theorem rational_positive_polynomial_floor (p : ℤ[X]) (a b : ℤ) (k : ℕ)
    (hb : 0 < b) (hdegree : p.natDegree ≤ k)
    (hpos : 0 < realEval p ((a : ℝ) / (b : ℝ))) :
    1 ≤ realEval p ((a : ℝ) / (b : ℝ)) * (b : ℝ) ^ k := by
  simpa only [abs_of_pos hpos] using
    rational_polynomial_floor p a b k hb hdegree hpos.ne'

/-- One finite small nonzero value excludes a specified rational fraction. -/
theorem ne_fraction_of_small_polynomial (x : ℝ) (p : ℤ[X])
    (a b : ℤ) (k : ℕ) (hb : 0 < b) (hdegree : p.natDegree ≤ k)
    (hne : realEval p x ≠ 0)
    (hsmall : |realEval p x| * (b : ℝ) ^ k < 1) :
    x ≠ (a : ℝ) / (b : ℝ) := by
  intro hrep
  rw [hrep] at hne hsmall
  exact (not_lt_of_ge (rational_polynomial_floor p a b k hb hdegree hne)) hsmall

/-- A finite certificate at B excludes every positive denominator at most B.
The numerator and representation need not be reduced. -/
theorem denominator_gt_of_polynomial_certificate (x : ℝ) (p : ℤ[X])
    (B k : ℕ) (hdegree : p.natDegree ≤ k) (hne : realEval p x ≠ 0)
    (hsmall : |realEval p x| * (B : ℝ) ^ k < 1)
    (a b : ℤ) (hb : 0 < b) (hrep : x = (a : ℝ) / (b : ℝ)) :
    (B : ℤ) < b := by
  by_contra hn
  have hbB : b ≤ (B : ℤ) := le_of_not_gt hn
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hbBR : (b : ℝ) ≤ (B : ℝ) := by exact_mod_cast hbB
  have hpow : (b : ℝ) ^ k ≤ (B : ℝ) ^ k := by gcongr
  have hsmallb : |realEval p x| * (b : ℝ) ^ k < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) hsmall
  exact ne_fraction_of_small_polynomial x p a b k hb hdegree hne hsmallb hrep

/-- Generic denominator-by-denominator receiver. The supplied polynomials
may vary with the denominator; their coefficients are always integers. -/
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

/-- Limit receiver with the degree-normalized quantity shown explicitly.
Nonzero values are required only cofinally. Unscaled convergence to zero
is not an adequate replacement for the limit hypothesis. -/
theorem irrational_of_scaled_values_tendsto_zero (x : ℝ)
    (p : ℕ → ℤ[X]) (degreeBound : ℕ → ℕ)
    (hdegree : ∀ n : ℕ, (p n).natDegree ≤ degreeBound n)
    (hnonzero : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ realEval (p n) x ≠ 0)
    (hlimit : ∀ b : ℕ, 0 < b →
      Tendsto (fun n : ℕ => |realEval (p n) x| * (b : ℝ) ^ degreeBound n)
        atTop (𝓝 0)) :
    Irrational x := by
  apply irrational_of_small_polynomials x
  intro b hb
  have hevent : ∀ᶠ n : ℕ in atTop,
      |realEval (p n) x| * (b : ℝ) ^ degreeBound n < 1 :=
    (hlimit b hb).eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
  obtain ⟨n, hn, hne⟩ := hnonzero N
  exact ⟨degreeBound n, p n, hdegree n, hne, hN n hn⟩

/-- Explicit threshold behind the quadratic-exponential receiver.
No limiting interchange or irrationality hypothesis is used. -/
theorem pow_mul_exp_neg_sq_lt_one (b c : ℝ) (k : ℕ)
    (hb : 0 < b) (hk : 0 < k) (hlarge : Real.log b < c * (k : ℝ)) :
    b ^ k * Real.exp (-(c * (k : ℝ) ^ 2)) < 1 := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hmul := mul_lt_mul_of_pos_left hlarge hkR
  have hnegative : (k : ℝ) * Real.log b - c * (k : ℝ) ^ 2 < 0 := by
    nlinarith only [hmul]
  calc
    b ^ k * Real.exp (-(c * (k : ℝ) ^ 2)) =
        Real.exp ((k : ℝ) * Real.log b - c * (k : ℝ) ^ 2) := by
      rw [← Real.exp_log (pow_pos hb k), Real.log_pow, ← Real.exp_add] <;>
        congr 1 <;> ring
    _ < 1 := Real.exp_lt_one_iff.mpr hnegative

/-- The actual research input: arbitrarily late integer polynomials of
degree at most k with strictly positive, quadratically exponential decay.
This proposition is not inhabited by any declaration in this file. -/
def CofinalQuadraticContraction (x c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, ∃ p : ℤ[X],
    N ≤ k ∧ p.natDegree ≤ k ∧ 0 < realEval p x ∧
      realEval p x ≤ Real.exp (-(c * (k : ℝ) ^ 2))

/-- Cofinal contraction beats the rational lattice spacing for each fixed
denominator. Positivity supplies the required nonvanishing. -/
theorem irrational_of_cofinal_quadratic_contraction (x c : ℝ)
    (hc : 0 < c) (H : CofinalQuadraticContraction x c) :
    Irrational x := by
  apply irrational_of_small_polynomials x
  intro b hb
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (b : ℝ) / c)
  obtain ⟨k, p, hk, hdegree, hpos, hupper⟩ := H (max N 1)
  have hNk : N ≤ k := (le_max_left N 1).trans hk
  have hk1 : 1 ≤ k := (le_max_right N 1).trans hk
  have hNkR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
  have hlarge : Real.log (b : ℝ) < c * (k : ℝ) := by
    have h := (div_lt_iff₀ hc).mp (lt_of_lt_of_le hN hNkR)
    simpa only [mul_comm] using h
  refine ⟨k, p, hdegree, hpos.ne', ?_⟩
  calc
    |realEval p x| * (b : ℝ) ^ k = realEval p x * (b : ℝ) ^ k := by
      rw [abs_of_pos hpos]
    _ ≤ Real.exp (-(c * (k : ℝ) ^ 2)) * (b : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hupper (pow_nonneg hbR.le k)
    _ < 1 := by
      simpa only [mul_comm] using
        pow_mul_exp_neg_sq_lt_one (b : ℝ) c k hbR
          (zero_lt_one.trans_le hk1) hlarge

/-- Exact scalar duality transfer. A reciprocal energy lower bound gives
the corresponding positive polynomial upper bound, when the readout is
proved for that same polynomial and real target. -/
theorem polynomial_bounds_of_scalar_duality (p : ℤ[X]) (x E A : ℝ)
    (hE : 0 < E) (hreadout : realEval p x * E = 1)
    (hlower : Real.exp A ≤ E) :
    0 < realEval p x ∧ realEval p x ≤ Real.exp (-A) := by
  have hvalue : realEval p x = 1 / E := (eq_div_iff hE.ne').mpr hreadout
  constructor
  · rw [hvalue]
    exact one_div_pos.mpr hE
  · calc
      realEval p x = 1 / E := hvalue
      _ ≤ 1 / Real.exp A :=
        (div_le_div_iff₀ hE (Real.exp_pos A)).2 (by simpa only [one_mul] using hlower)
      _ = Real.exp (-A) := by rw [Real.exp_neg, one_div]

/-- An energy formulation still requires a same-polynomial exact readout
and a cofinal quantitative growth theorem. No probability input supplies
either hypothesis automatically. -/
theorem irrational_of_cofinal_scalar_duality (x c : ℝ) (hc : 0 < c)
    (H : ∀ N : ℕ, ∃ k : ℕ, ∃ p : ℤ[X], ∃ E : ℝ,
      N ≤ k ∧ p.natDegree ≤ k ∧ 0 < E ∧ realEval p x * E = 1 ∧
        Real.exp (c * (k : ℝ) ^ 2) ≤ E) :
    Irrational x := by
  apply irrational_of_cofinal_quadratic_contraction x c hc
  intro N
  obtain ⟨k, p, E, hk, hdegree, hE, hreadout, hlower⟩ := H N
  obtain ⟨hpos, hupper⟩ :=
    polynomial_bounds_of_scalar_duality p x E (c * (k : ℝ) ^ 2)
      hE hreadout hlower
  exact ⟨k, p, hk, hdegree, hpos, hupper⟩

/-- Conditional endpoint for Mathlib's actual zeta(7). The contraction
family is an explicit theorem argument, not an asserted construction. -/
theorem zeta7_irrational_of_polynomial_contraction (c : ℝ) (hc : 0 < c)
    (H : CofinalQuadraticContraction (riemannZeta (7 : ℂ)).re c) :
    Irrational (riemannZeta (7 : ℂ)).re :=
  irrational_of_cofinal_quadratic_contraction (riemannZeta (7 : ℂ)).re c hc H

end ZetaSevenPolynomialContraction
