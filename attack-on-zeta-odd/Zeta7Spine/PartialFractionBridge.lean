import Zeta7Spine.AffineMomentDeterminant
import Zeta7Spine.LagrangeRemainder

/-!
# B07: exact partial fractions for the constructed rational moments

The interpolation nodes are the negative squares of the positive distinct
natural poles. Their node polynomial and cofactor denominators agree with
the finite definitions in the affine-moment edge, including the signs.

The cleared polynomial identity and its rational pointwise form are proved
from the Lagrange-remainder edge. No partial-fraction identity is assumed.
The pointwise theorem states the nonpole condition explicitly. Both
identities include an empty pole list.

Prepared source and static inspection only. No assistant-local Lean, Lake,
kernel execution, or numerical evaluation has been performed. Intended
environment: Lean 4.33.0 and Mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d.
-/

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace Zeta7Spine.PartialFractionBridge

/-- The interpolation nodes for factors `X + poles_j^2`. -/
def negativeSquareNodes {h : ℕ} (poles : Fin h → ℕ) : Fin h → ℚ :=
  fun j => -((poles j : ℚ) ^ (2 : ℕ))

/-- The pole polynomial with the factor at one index omitted. -/
def poleCofactor {h : ℕ} (poles : Fin h → ℕ) (j : Fin h) : ℚ[X] :=
  ∏ l ∈ Finset.univ.erase j, (X + C ((poles l : ℚ) ^ (2 : ℕ)))

/-- Positive distinct natural poles have distinct negative squares. -/
theorem negativeSquareNodes_injective {h : ℕ}
    (poles : Fin h → ℕ) (hp : AffineMomentDeterminant.PoleHypotheses poles) :
    Function.Injective (negativeSquareNodes poles) := by
  intro i j hij
  change -((poles i : ℚ) ^ (2 : ℕ)) =
    -((poles j : ℚ) ^ (2 : ℕ)) at hij
  have hsquare : (poles i : ℚ) ^ (2 : ℕ) =
      (poles j : ℚ) ^ (2 : ℕ) := neg_injective hij
  have hi : (0 : ℚ) < (poles i : ℚ) := by exact_mod_cast hp.positive i
  have hj : (0 : ℚ) < (poles j : ℚ) := by exact_mod_cast hp.positive j
  have hproduct : ((poles i : ℚ) - (poles j : ℚ)) *
      ((poles i : ℚ) + (poles j : ℚ)) = 0 := by
    nlinarith only [hsquare]
  have hdiff : (poles i : ℚ) - (poles j : ℚ) = 0 :=
    (mul_eq_zero.mp hproduct).resolve_right (add_pos hi hj).ne'
  have hcast : (poles i : ℚ) = (poles j : ℚ) := sub_eq_zero.mp hdiff
  apply hp.injective
  exact_mod_cast hcast

theorem nodePolynomial_negativeSquareNodes {h : ℕ} (poles : Fin h → ℕ) :
    LagrangeRemainder.nodePolynomial (negativeSquareNodes poles) =
      AffineMomentDeterminant.polePolynomial poles := by
  simp only [LagrangeRemainder.nodePolynomial, negativeSquareNodes,
    AffineMomentDeterminant.polePolynomial, map_neg, sub_neg_eq_add]

theorem nodeCofactor_negativeSquareNodes {h : ℕ}
    (poles : Fin h → ℕ) (j : Fin h) :
    LagrangeRemainder.nodeCofactor (negativeSquareNodes poles) j =
      poleCofactor poles j := by
  simp only [LagrangeRemainder.nodeCofactor, negativeSquareNodes,
    poleCofactor, map_neg, sub_neg_eq_add]

/-- The ordered node differences give precisely the residue denominator
already used by the affine-moment construction. -/
theorem nodeDenominator_negativeSquareNodes {h : ℕ}
    (poles : Fin h → ℕ) (j : Fin h) :
    LagrangeRemainder.nodeDenominator (negativeSquareNodes poles) j =
      AffineMomentDeterminant.residueDenominator poles j := by
  unfold LagrangeRemainder.nodeDenominator
    AffineMomentDeterminant.residueDenominator
  apply Finset.prod_congr rfl
  intro l _
  simp only [negativeSquareNodes]
  ring

theorem residueDenominator_ne_zero {h : ℕ}
    (poles : Fin h → ℕ) (hp : AffineMomentDeterminant.PoleHypotheses poles)
    (j : Fin h) :
    AffineMomentDeterminant.residueDenominator poles j ≠ 0 := by
  rw [← nodeDenominator_negativeSquareNodes poles j]
  exact LagrangeRemainder.nodeDenominator_ne_zero
    (negativeSquareNodes poles) (negativeSquareNodes_injective poles hp) j

theorem polePolynomial_eq_factor_mul_cofactor {h : ℕ}
    (poles : Fin h → ℕ) (j : Fin h) :
    AffineMomentDeterminant.polePolynomial poles =
      (X + C ((poles j : ℚ) ^ (2 : ℕ))) * poleCofactor poles j := by
  simpa only [nodePolynomial_negativeSquareNodes,
    nodeCofactor_negativeSquareNodes, negativeSquareNodes, map_neg, sub_neg_eq_add] using
    (LagrangeRemainder.nodePolynomial_eq_factor_mul_cofactor
      (negativeSquareNodes poles) j)

/-- The actual numerator, quotient and residues satisfy the exact cleared
partial-fraction identity as rational polynomials. -/
theorem cleared_partial_fraction_identity {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ)
    (hp : AffineMomentDeterminant.PoleHypotheses poles) (n : ℕ) :
    W * X ^ n =
      AffineMomentDeterminant.quotientMoment W poles n *
        AffineMomentDeterminant.polePolynomial poles +
      ∑ j : Fin h,
        C (AffineMomentDeterminant.residue W poles n j) * poleCofactor poles j := by
  simpa only [nodePolynomial_negativeSquareNodes,
    nodeCofactor_negativeSquareNodes, nodeDenominator_negativeSquareNodes,
    negativeSquareNodes, AffineMomentDeterminant.quotientMoment,
    AffineMomentDeterminant.residue] using
    (LagrangeRemainder.eq_divByMonic_mul_add_sum
      (W * X ^ n) (negativeSquareNodes poles)
      (negativeSquareNodes_injective poles hp))

/-- The common denominator does not vanish away from every specified pole. -/
theorem polePolynomial_eval_ne_zero {h : ℕ}
    (poles : Fin h → ℕ) (x : ℚ)
    (hnonpole : ∀ j : Fin h, x + (poles j : ℚ) ^ (2 : ℕ) ≠ 0) :
    (AffineMomentDeterminant.polePolynomial poles).eval x ≠ 0 := by
  rw [AffineMomentDeterminant.polePolynomial, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using
    hnonpole j

/-- The pointwise rational partial fractions follow from the cleared
polynomial identity. Every canceled denominator is explicitly nonzero. -/
theorem partial_fraction_eval {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ)
    (hp : AffineMomentDeterminant.PoleHypotheses poles) (n : ℕ) (x : ℚ)
    (hnonpole : ∀ j : Fin h, x + (poles j : ℚ) ^ (2 : ℕ) ≠ 0) :
    (W * X ^ n).eval x / (AffineMomentDeterminant.polePolynomial poles).eval x =
      (AffineMomentDeterminant.quotientMoment W poles n).eval x +
      ∑ j : Fin h, AffineMomentDeterminant.residue W poles n j /
        (x + (poles j : ℚ) ^ (2 : ℕ)) := by
  have hD := polePolynomial_eval_ne_zero poles x hnonpole
  have hfactor (j : Fin h) :
      (AffineMomentDeterminant.polePolynomial poles).eval x =
        (x + (poles j : ℚ) ^ (2 : ℕ)) * (poleCofactor poles j).eval x := by
    rw [polePolynomial_eq_factor_mul_cofactor poles j]
    simp only [Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
  have heval : (W * X ^ n).eval x =
      (AffineMomentDeterminant.quotientMoment W poles n).eval x *
        (AffineMomentDeterminant.polePolynomial poles).eval x +
      ∑ j : Fin h,
        AffineMomentDeterminant.residue W poles n j * (poleCofactor poles j).eval x := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_finsetSum, Polynomial.eval_C] using
      congrArg (fun P : ℚ[X] => P.eval x)
        (cleared_partial_fraction_identity W poles hp n)
  apply (div_eq_iff hD).mpr
  calc
    (W * X ^ n).eval x =
        (AffineMomentDeterminant.quotientMoment W poles n).eval x *
          (AffineMomentDeterminant.polePolynomial poles).eval x +
        ∑ j : Fin h,
          AffineMomentDeterminant.residue W poles n j * (poleCofactor poles j).eval x :=
      heval
    _ = ((AffineMomentDeterminant.quotientMoment W poles n).eval x +
        ∑ j : Fin h, AffineMomentDeterminant.residue W poles n j /
          (x + (poles j : ℚ) ^ (2 : ℕ))) *
            (AffineMomentDeterminant.polePolynomial poles).eval x := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hfactor j, ← mul_assoc, div_mul_cancel₀ _ (hnonpole j)]

end Zeta7Spine.PartialFractionBridge
