import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
# E07: the exact cleared partial-fraction polynomial identity

For finitely many distinct rational nodes, the remainder after division
by their monic node polynomial is its Lagrange interpolant at those nodes.
Consequently every rational polynomial is the quotient times the node
polynomial plus the explicit residue-cofactor sum.

The proof uses the pinned Mathlib interpolation theorem and proves the
remainder's degree and evaluation hypotheses from monic division. The
identity is not an assumption. Its statement includes the empty node set:
the node polynomial is then one and the residue sum is zero.

Prepared source and static inspection only. No assistant-local Lean, Lake,
kernel execution, or numerical evaluation has been performed. Intended
environment: Lean 4.33.0 and Mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d.
-/

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace Zeta7Spine.LagrangeRemainder

/-- The monic polynomial vanishing at all the supplied nodes. -/
def nodePolynomial {h : ℕ} (z : Fin h → ℚ) : ℚ[X] :=
  ∏ j : Fin h, (X - C (z j))

/-- The node polynomial with the factor at one index omitted. -/
def nodeCofactor {h : ℕ} (z : Fin h → ℚ) (j : Fin h) : ℚ[X] :=
  ∏ l ∈ Finset.univ.erase j, (X - C (z l))

/-- The value of the cofactor at its omitted node, with the exact sign. -/
def nodeDenominator {h : ℕ} (z : Fin h → ℚ) (j : Fin h) : ℚ :=
  ∏ l ∈ Finset.univ.erase j, (z j - z l)

theorem nodePolynomial_monic {h : ℕ} (z : Fin h → ℚ) :
    (nodePolynomial z).Monic := by
  change (Lagrange.nodal Finset.univ z).Monic
  exact Lagrange.nodal_monic

theorem nodePolynomial_degree {h : ℕ} (z : Fin h → ℚ) :
    (nodePolynomial z).degree = (h : WithBot ℕ) := by
  change (Lagrange.nodal (Finset.univ : Finset (Fin h)) z).degree = _
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (Lagrange.degree_nodal (s := (Finset.univ : Finset (Fin h))) (v := z))

theorem nodePolynomial_eval {h : ℕ} (z : Fin h → ℚ) (j : Fin h) :
    (nodePolynomial z).eval (z j) = 0 := by
  change (Lagrange.nodal Finset.univ z).eval (z j) = 0
  exact Lagrange.eval_nodal_at_node (Finset.mem_univ j)

theorem nodePolynomial_eq_factor_mul_cofactor {h : ℕ}
    (z : Fin h → ℚ) (j : Fin h) :
    nodePolynomial z = (X - C (z j)) * nodeCofactor z j := by
  change Lagrange.nodal Finset.univ z =
    (X - C (z j)) * Lagrange.nodal (Finset.univ.erase j) z
  exact Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ j)

theorem nodeCofactor_eval {h : ℕ} (z : Fin h → ℚ) (j : Fin h) :
    (nodeCofactor z j).eval (z j) = nodeDenominator z j := by
  simp only [nodeCofactor, nodeDenominator, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Distinct nodes make each residue denominator nonzero. -/
theorem nodeDenominator_ne_zero {h : ℕ}
    (z : Fin h → ℚ) (hz : Function.Injective z) (j : Fin h) :
    nodeDenominator z j ≠ 0 := by
  unfold nodeDenominator
  apply Finset.prod_ne_zero_iff.mpr
  intro l hl
  apply sub_ne_zero.mpr
  intro heq
  exact (Finset.mem_erase.mp hl).1 (hz heq).symm

/-- The monic remainder is the explicit Lagrange residue-cofactor sum.
No nonempty-node hypothesis is needed. -/
theorem modByMonic_eq_sum {h : ℕ}
    (S : ℚ[X]) (z : Fin h → ℚ) (hz : Function.Injective z) :
    S %ₘ nodePolynomial z =
      ∑ j : Fin h, C (S.eval (z j) / nodeDenominator z j) * nodeCofactor z j := by
  have hinj : Set.InjOn z (↑(Finset.univ : Finset (Fin h))) := by
    intro i _ j _ hij
    exact hz hij
  have hdegree : (S %ₘ nodePolynomial z).degree <
      ((Finset.univ : Finset (Fin h)).card : WithBot ℕ) := by
    simpa only [nodePolynomial_degree, Finset.card_univ, Fintype.card_fin] using
      (Polynomial.degree_modByMonic_lt S (nodePolynomial_monic z))
  have hinterpolate : S %ₘ nodePolynomial z =
      Lagrange.interpolate Finset.univ z (fun j : Fin h => S.eval (z j)) := by
    apply Lagrange.eq_interpolate_of_eval_eq
      (fun j : Fin h => S.eval (z j)) hinj hdegree
    intro j _
    rw [Polynomial.modByMonic_eq_sub_mul_div]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, nodePolynomial_eval,
      zero_mul, sub_zero]
  calc
    S %ₘ nodePolynomial z =
        Lagrange.interpolate Finset.univ z (fun j : Fin h => S.eval (z j)) :=
      hinterpolate
    _ = ∑ j : Fin h,
        C (S.eval (z j) / nodeDenominator z j) * nodeCofactor z j := by
      simpa only [nodeDenominator, nodeCofactor] using
        (Lagrange.interpolate_eq_sum
          (s := (Finset.univ : Finset (Fin h))) (v := z)
          (fun j : Fin h => S.eval (z j)))

/-- The exact cleared partial-fraction identity for every rational polynomial.
The numerator, quotient and residue coefficients are all explicitly defined. -/
theorem eq_divByMonic_mul_add_sum {h : ℕ}
    (S : ℚ[X]) (z : Fin h → ℚ) (hz : Function.Injective z) :
    S = (S /ₘ nodePolynomial z) * nodePolynomial z +
      ∑ j : Fin h, C (S.eval (z j) / nodeDenominator z j) * nodeCofactor z j := by
  calc
    S = S %ₘ nodePolynomial z +
        nodePolynomial z * (S /ₘ nodePolynomial z) :=
      (Polynomial.modByMonic_add_div S (nodePolynomial z)).symm
    _ = (S /ₘ nodePolynomial z) * nodePolynomial z +
        ∑ j : Fin h,
          C (S.eval (z j) / nodeDenominator z j) * nodeCofactor z j := by
      rw [modByMonic_eq_sum S z hz]
      ring

end Zeta7Spine.LagrangeRemainder
