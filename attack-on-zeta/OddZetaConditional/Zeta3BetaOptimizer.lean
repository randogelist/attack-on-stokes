import OddZetaConditional.Zeta3CauchyComparison
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
# A rational optimizer for every finite beta matrix

The coefficients are residues of an explicitly constructed polynomial
remainder at the distinct nodes 0,-1,...,-n. Lagrange interpolation gives
their sum and their Cauchy transforms. Two adjacent evaluations give the
beta-kernel equation. This is finite rational algebra.

These are comparison-matrix coefficients, not the reciprocal-cube
annihilator coefficients used to define the original determinant roots.
No error enclosure, arithmetic cofinality, or irrationality is assumed.

PREPARED_SOURCE: static preparation only; no native result is claimed for
this new module.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta3BetaOptimizer

open Polynomial
open scoped BigOperators Matrix

/-- The interpolation nodes of the finite Cauchy denominator. -/
def node (n : ℕ) (i : Fin (n + 1)) : ℚ := -(i.val : ℚ)

/-- The distinct positive zeros used for the two adjacent evaluations. -/
def positiveNode (n : ℕ) (i : Fin (n + 2)) : ℚ := (i.val : ℚ) + 1

def denominator (n : ℕ) : ℚ[X] :=
  Lagrange.nodal Finset.univ (node n)

def numerator (n : ℕ) : ℚ[X] :=
  Lagrange.nodal Finset.univ (positiveNode n)

def scale (n : ℕ) : ℚ := ((n : ℚ) + 1) * ((n : ℚ) + 2)

def gamma (n : ℕ) : ℚ := (n : ℚ) ^ 2 + 3 * (n : ℚ) + 3

def levelRat (n : ℕ) : ℚ := 1 / (scale n) ^ 2

/-- The remainder is defined recursively, so its degree and leading
coefficient require only a single-step polynomial calculation. -/
def remainder : ℕ → ℚ[X]
  | 0 => C 2
  | n + 1 =>
      (X - C ((n : ℚ) + 3)) * remainder n +
        C (2 * ((n : ℚ) + 2) ^ 3) * denominator n

theorem node_injective (n : ℕ) : Function.Injective (node n) := by
  intro i j hij
  apply Fin.ext
  have h : (i.val : ℚ) = (j.val : ℚ) := neg_injective hij
  exact_mod_cast h

theorem denominator_zero : denominator 0 = X := by
  simp [denominator, Lagrange.nodal, node]

private theorem polynomial_C_two : (C (2 : ℚ) : ℚ[X]) = 2 := by
  calc
    (C (2 : ℚ) : ℚ[X]) = C (1 + 1) := by norm_num
    _ = (1 : ℚ[X]) + 1 := by simp only [map_add, map_one]
    _ = 2 := by norm_num

private theorem polynomial_C_three : (C (3 : ℚ) : ℚ[X]) = 3 := by
  calc
    (C (3 : ℚ) : ℚ[X]) = C ((1 + 1) + 1) := by norm_num
    _ = ((1 : ℚ[X]) + 1) + 1 := by simp only [map_add, map_one]
    _ = 3 := by norm_num

theorem numerator_zero : numerator 0 = (X - C 1) * (X - C 2) := by
  norm_num [numerator, Lagrange.nodal, positiveNode, Fin.prod_univ_succ,
    polynomial_C_two]

theorem denominator_succ (n : ℕ) :
    denominator (n + 1) = (X + C ((n : ℚ) + 1)) * denominator n := by
  change (∏ i : Fin ((n + 1) + 1), (X - C (-(i.val : ℚ)))) =
    (X + C ((n : ℚ) + 1)) * ∏ i : Fin (n + 1), (X - C (-(i.val : ℚ)))
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one,
    map_neg, sub_neg_eq_add]
  exact mul_comm _ _

theorem numerator_succ (n : ℕ) :
    numerator (n + 1) = (X - C ((n : ℚ) + 3)) * numerator n := by
  change (∏ i : Fin ((n + 2) + 1), (X - C ((i.val : ℚ) + 1))) =
    (X - C ((n : ℚ) + 3)) * ∏ i : Fin (n + 2), (X - C ((i.val : ℚ) + 1))
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_ofNat]
  have h : ((n : ℚ) + 2) + 1 = (n : ℚ) + 3 := by ring
  rw [h]
  exact mul_comm _ _

theorem denominator_natDegree (n : ℕ) :
    (denominator n).natDegree = n + 1 := by
  simp [denominator]

theorem denominator_monic (n : ℕ) : (denominator n).Monic :=
  Lagrange.nodal_monic

theorem denominator_top_coeff (n : ℕ) :
    (denominator n).coeff (n + 1) = 1 := by
  rw [← denominator_natDegree]
  exact (denominator_monic n).leadingCoeff

/-- Exact polynomial division, proved without an infinite expansion. -/
theorem numerator_eq_quotient_add_remainder (n : ℕ) :
    numerator n = (X - C (gamma n)) * denominator n + remainder n := by
  induction n with
  | zero =>
      rw [numerator_zero, denominator_zero]
      norm_num [gamma, remainder, polynomial_C_two, polynomial_C_three] <;> ring
  | succ n ih =>
      rw [numerator_succ, ih, denominator_succ, remainder]
      simp only [gamma, Nat.cast_add, Nat.cast_one, map_add, map_mul, map_pow,
        map_zero, map_one, map_ofNat]
      ring

theorem remainder_natDegree_le (n : ℕ) :
    (remainder n).natDegree ≤ n := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
      rw [remainder]
      apply natDegree_add_le_of_degree_le
      · calc
          ((X - C ((n : ℚ) + 3)) * remainder n).natDegree
              ≤ (X - C ((n : ℚ) + 3)).natDegree + (remainder n).natDegree :=
            natDegree_mul_le
          _ = 1 + (remainder n).natDegree := by rw [natDegree_X_sub_C]
          _ ≤ n + 1 := by omega
      · exact (natDegree_C_mul_le _ _).trans (denominator_natDegree n).le

/-- The exact normalization coefficient follows from
ell_(n+1)=ell_n+2(n+2)^3. -/
theorem remainder_top_coeff (n : ℕ) :
    (remainder n).coeff n = (scale n) ^ 2 / 2 := by
  induction n with
  | zero => norm_num [remainder, scale]
  | succ n ih =>
      have hz : (remainder n).coeff (n + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (remainder_natDegree_le n))
      rw [remainder, coeff_add, coeff_X_sub_C_mul, coeff_C_mul, hz,
        mul_zero, sub_zero, denominator_top_coeff, mul_one, ih]
      simp only [scale, Nat.cast_add, Nat.cast_one]
      ring

theorem remainder_degree_lt (n : ℕ) :
    (remainder n).degree < (Finset.univ : Finset (Fin (n + 1))).card := by
  have h : (remainder n).natDegree < n + 1 :=
    Nat.lt_succ_of_le (remainder_natDegree_le n)
  have hc : ((remainder n).natDegree : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ) :=
    WithBot.coe_lt_coe.mpr h
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (lt_of_le_of_lt (degree_le_natDegree (p := remainder n)) hc)

/-- Rational barycentric residues; no factorial formula is required. -/
def residue (n : ℕ) (i : Fin (n + 1)) : ℚ :=
  (remainder n).eval (node n i) /
    ∏ j ∈ Finset.univ.erase i, (node n i - node n j)

theorem residue_sum (n : ℕ) :
    (∑ i, residue n i) = (scale n) ^ 2 / 2 := by
  have h := Lagrange.coeff_eq_sum (node_injective n).injOn (remainder_degree_lt n)
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
    residue, remainder_top_coeff] using h.symm

theorem denominator_eval_ne_zero (n : ℕ) (z : ℚ) (hz : 0 < z) :
    (denominator n).eval z ≠ 0 := by
  apply Lagrange.eval_nodal_not_at_node
  intro i _
  have hi : 0 ≤ (i.val : ℚ) := Nat.cast_nonneg _
  unfold node
  linarith

theorem numerator_eval_zero (n j : ℕ) (hj : j < n + 2) :
    (numerator n).eval ((j : ℚ) + 1) = 0 := by
  exact Lagrange.eval_nodal_at_node
    (s := Finset.univ) (v := positiveNode n) (i := ⟨j, hj⟩) (Finset.mem_univ _)

/-- First barycentric interpolation formula, expressed as partial fractions. -/
theorem residue_partial_fraction (n : ℕ) (z : ℚ) (hz : 0 < z) :
    (∑ i, residue n i / (z + (i.val : ℚ))) =
      (remainder n).eval z / (denominator n).eval z := by
  have hnodes : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), z ≠ node n i := by
    intro i _
    have hi : 0 ≤ (i.val : ℚ) := Nat.cast_nonneg _
    unfold node
    linarith
  have he := congrArg (Polynomial.eval z)
    (Lagrange.eq_interpolate (node_injective n).injOn (remainder_degree_lt n))
  rw [Lagrange.eval_interpolate_not_at_node _ hnodes] at he
  have hsum :
      (∑ i, Lagrange.nodalWeight Finset.univ (node n) i *
        (z - node n i)⁻¹ * (remainder n).eval (node n i)) =
      ∑ i, residue n i / (z + (i.val : ℚ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal]
    simp only [residue, node, sub_neg_eq_add, div_eq_mul_inv]
    ring
  rw [hsum] at he
  apply (eq_div_iff (denominator_eval_ne_zero n z hz)).2
  simpa only [denominator, mul_comm] using he.symm

/-- The positive numerator zeros turn the Cauchy transform into a linear
function at all n+2 positive test nodes. -/
theorem residue_cauchy_sum (n j : ℕ) (hj : j < n + 2) :
    (∑ i, residue n i / (((j : ℚ) + 1) + (i.val : ℚ))) =
      gamma n - ((j : ℚ) + 1) := by
  have hz : 0 < (j : ℚ) + 1 := by positivity
  rw [residue_partial_fraction n _ hz]
  apply (div_eq_iff (denominator_eval_ne_zero n _ hz)).2
  have he := congrArg (Polynomial.eval ((j : ℚ) + 1))
    (numerator_eq_quotient_add_remainder n)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C,
    numerator_eval_zero n j hj] at he
  linear_combination -he

private theorem beta_reciprocal_difference (x : ℚ) (hx : 0 < x) :
    1 / (2 * x * (x + 1)) = (1 / 2) * (1 / x - 1 / (x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  field_simp [hx.ne', hx1.ne'] <;> ring

/-- Two adjacent Cauchy evaluations give the unnormalized beta equation. -/
theorem residue_beta_row (n : ℕ) (j : Fin (n + 1)) :
    (∑ i, (1 / (2 * ((j.val : ℚ) + (i.val : ℚ) + 1) *
        ((j.val : ℚ) + (i.val : ℚ) + 2))) * residue n i) = 1 / 2 := by
  have h0 := residue_cauchy_sum n j.val (by omega)
  have h1 := residue_cauchy_sum n (j.val + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at h1
  have he :
      (∑ i, (1 / (2 * ((j.val : ℚ) + (i.val : ℚ) + 1) *
          ((j.val : ℚ) + (i.val : ℚ) + 2))) * residue n i) =
        (1 / 2) * ((∑ i, residue n i / (((j.val : ℚ) + 1) + (i.val : ℚ))) -
          ∑ i, residue n i / ((((j.val : ℚ) + 1) + 1) + (i.val : ℚ))) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hx : 0 < (j.val : ℚ) + (i.val : ℚ) + 1 := by positivity
    have hc := beta_reciprocal_difference _ hx
    have ha : ((j.val : ℚ) + (i.val : ℚ) + 1) + 1 =
        (j.val : ℚ) + (i.val : ℚ) + 2 := by ring
    have hb : ((j.val : ℚ) + 1) + (i.val : ℚ) =
        (j.val : ℚ) + (i.val : ℚ) + 1 := by ring
    have hd : (((j.val : ℚ) + 1) + 1) + (i.val : ℚ) =
        (j.val : ℚ) + (i.val : ℚ) + 2 := by ring
    rw [ha] at hc
    rw [hc, hb, hd]
    simp only [div_eq_mul_inv]
    ring
  rw [he, h0, h1]
  ring

/-- These rational coefficients optimize the comparison beta matrix. -/
def coefficientsRat (n : ℕ) (i : Fin (n + 1)) : ℚ :=
  (2 * levelRat n) * residue n i

theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

theorem coefficientsRat_sum (n : ℕ) :
    (∑ i, coefficientsRat n i) = 1 := by
  simp only [coefficientsRat]
  rw [← Finset.mul_sum, residue_sum]
  unfold levelRat
  field_simp [(scale_pos n).ne'] <;> ring

theorem coefficientsRat_beta_row (n : ℕ) (j : Fin (n + 1)) :
    (∑ i, (1 / (2 * ((j.val : ℚ) + (i.val : ℚ) + 1) *
        ((j.val : ℚ) + (i.val : ℚ) + 2))) * coefficientsRat n i) = levelRat n := by
  calc
    (∑ i, (1 / (2 * ((j.val : ℚ) + (i.val : ℚ) + 1) *
        ((j.val : ℚ) + (i.val : ℚ) + 2))) * coefficientsRat n i) =
        (2 * levelRat n) * ∑ i, (1 / (2 * ((j.val : ℚ) + (i.val : ℚ) + 1) *
          ((j.val : ℚ) + (i.val : ℚ) + 2))) * residue n i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold coefficientsRat
      ring
    _ = levelRat n := by rw [residue_beta_row]; ring

/-- The real comparison coefficients are casts of the constructed
rational coefficients, and are separate from the actual annihilator. -/
def coefficients (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  (coefficientsRat n i : ℝ)

theorem coefficients_sum (n : ℕ) : (∑ i, coefficients n i) = 1 := by
  change (∑ i, (coefficientsRat n i : ℝ)) = 1
  exact_mod_cast coefficientsRat_sum n

theorem levelRat_cast (n : ℕ) :
    (levelRat n : ℝ) = 1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) := by
  simp [levelRat, scale, mul_pow]

theorem betaMatrix_mulVec_coefficients (n : ℕ) :
    (Zeta3CauchyComparison.betaMatrix (n + 1)) *ᵥ coefficients n =
      fun _ => (levelRat n : ℝ) := by
  funext j
  change (∑ i, (Zeta3CauchyComparison.betaMatrix (n + 1)) j i *
    (coefficientsRat n i : ℝ)) = (levelRat n : ℝ)
  simp only [Zeta3CauchyComparison.betaMatrix_apply]
  have h := congrArg (fun q : ℚ => (q : ℝ)) (coefficientsRat_beta_row n j)
  push_cast at h
  exact h

/-- At every finite order, a constructed normalized real beta-kernel
vector has exactly the required reciprocal quartic level. -/
theorem beta_optimizer_exists (n : ℕ) :
    ∃ d : Fin (n + 1) → ℝ, (∑ i, d i) = 1 ∧
      (Zeta3CauchyComparison.betaMatrix (n + 1)) *ᵥ d =
        (fun _ => 1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2)) := by
  refine ⟨coefficients n, coefficients_sum n, ?_⟩
  simpa only [levelRat_cast] using betaMatrix_mulVec_coefficients n

end AttackOnZeta.Zeta3BetaOptimizer
