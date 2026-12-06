import Zeta7Spine.AffineMomentDeterminant
import Zeta7Spine.WeightedVandermonde
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# B08: the actual moment determinant's leading coefficient

The slope matrix of the finite affine Bernoulli moment determinant is the
residue-weighted Hankel matrix at the negative squared poles. The published
weighted Vandermonde edge therefore evaluates its determinant exactly.

The coefficient at the matrix dimension is a signed product even when the
numerator vanishes at some pole. If the numerator is nonzero at every pole,
the determinant is nonzero, its degree is exactly the matrix dimension,
and the product is its leading coefficient. A finite separation condition
supplies this nonvanishing for the prescribed numerator weight polynomial.

This bridge imports the published E06 and E08 edges and is independent of
the partial-fraction bridge. It supplies finite algebra, not positivity of
the determinant at the actual zeta value or a cofinal denominator budget.
Prepared source and static inspection are distinct from a native work pass
or final certification.
-/

set_option autoImplicit false
noncomputable section

open Polynomial
open scoped BigOperators

namespace Zeta7Spine.LeadingCoefficientBridge

/-- The rational nodes associated with the natural poles. -/
def poleNodes {h : ℕ} (poles : Fin h → ℕ) : Fin h → ℚ :=
  fun j => -((poles j : ℚ) ^ (2 : ℕ))

/-- The numerators of the residue weights in the slope matrix. -/
def poleNumerators {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ) : Fin h → ℚ :=
  fun j => (poles j : ℚ) ^ (6 : ℕ) * W.eval (poleNodes poles j)

private theorem natCastSquare_injective :
    Function.Injective (fun n : ℕ => (n : ℚ) ^ (2 : ℕ)) := by
  intro a b hsq
  have habs : |(a : ℚ)| = |(b : ℚ)| :=
    (sq_eq_sq_iff_abs_eq_abs (a : ℚ) (b : ℚ)).mp hsq
  have ha : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  have hb : (0 : ℚ) ≤ (b : ℚ) := Nat.cast_nonneg b
  have heq : (a : ℚ) = (b : ℚ) := by
    simpa only [abs_of_nonneg ha, abs_of_nonneg hb] using habs
  exact Nat.cast_injective heq

/-- Injective natural poles give distinct negative-square nodes. -/
theorem poleNodes_injective {h : ℕ} (poles : Fin h → ℕ)
    (hinj : Function.Injective poles) : Function.Injective (poleNodes poles) := by
  intro i j hij
  apply hinj
  apply natCastSquare_injective
  change -((poles i : ℚ) ^ (2 : ℕ)) = -((poles j : ℚ) ^ (2 : ℕ)) at hij
  exact neg_injective hij

/-- The node-denominator sign agrees exactly with the moment constructor. -/
theorem nodeDenominator_poleNodes {h : ℕ}
    (poles : Fin h → ℕ) (j : Fin h) :
    WeightedVandermonde.nodeDenominator (poleNodes poles) j =
      AffineMomentDeterminant.residueDenominator poles j := by
  simp only [WeightedVandermonde.nodeDenominator,
    AffineMomentDeterminant.residueDenominator, poleNodes]
  apply Finset.prod_congr rfl
  intro l _
  ring

/-- The actual slope matrix is the explicitly constructed residue-weighted Hankel matrix. -/
theorem slopeMatrix_eq_residueWeightedHankel {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ) :
    AffineMomentDeterminant.slopeMatrix W poles =
      WeightedVandermonde.weightedHankel (poleNodes poles)
        (WeightedVandermonde.residueWeights (poleNodes poles)
          (poleNumerators W poles)) := by
  ext i l
  simp only [AffineMomentDeterminant.slopeMatrix,
    AffineMomentDeterminant.momentSlope, WeightedVandermonde.weightedHankel]
  apply Finset.sum_congr rfl
  intro j _
  rw [WeightedVandermonde.residueWeights, nodeDenominator_poleNodes]
  simp only [AffineMomentDeterminant.residue, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, poleNumerators, poleNodes, div_eq_mul_inv]
  ring

/-- Exact slope determinant, allowing zeros of the numerator at the poles. -/
theorem slopeMatrix_det {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ)
    (hp : AffineMomentDeterminant.PoleHypotheses poles) :
    (AffineMomentDeterminant.slopeMatrix W poles).det =
      (-1 : ℚ) ^ (h * (h - 1) / 2) *
        ∏ j : Fin h, (poles j : ℚ) ^ (6 : ℕ) * W.eval (poleNodes poles j) := by
  rw [slopeMatrix_eq_residueWeightedHankel]
  simpa only [poleNumerators] using
    (WeightedVandermonde.det_residueWeightedHankel
      (poleNodes poles) (poleNumerators W poles)
      (poleNodes_injective poles hp.injective))

/-- The actual determinant's coefficient at its dimension is the exact finite product. -/
theorem momentDeterminant_coeff_card_product {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ)
    (hp : AffineMomentDeterminant.PoleHypotheses poles) :
    (AffineMomentDeterminant.momentDeterminant W poles).coeff h =
      (-1 : ℚ) ^ (h * (h - 1) / 2) *
        ∏ j : Fin h, (poles j : ℚ) ^ (6 : ℕ) * W.eval (poleNodes poles j) := by
  rw [AffineMomentDeterminant.momentDeterminant_coeff_card, slopeMatrix_det W poles hp]

/-- Pole positivity and numerator nonvanishing prove slope nonsingularity. -/
theorem slopeMatrix_det_ne_zero {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ)
    (hp : AffineMomentDeterminant.PoleHypotheses poles)
    (hW : ∀ j : Fin h, W.eval (poleNodes poles j) ≠ 0) :
    (AffineMomentDeterminant.slopeMatrix W poles).det ≠ 0 := by
  rw [slopeMatrix_eq_residueWeightedHankel]
  apply WeightedVandermonde.det_residueWeightedHankel_ne_zero
    (poleNodes poles) (poleNumerators W poles) (poleNodes_injective poles hp.injective)
  intro j
  change (poles j : ℚ) ^ (6 : ℕ) * W.eval (poleNodes poles j) ≠ 0
  exact mul_ne_zero
    (pow_ne_zero 6 (Nat.cast_ne_zero.mpr (hp.positive j).ne')) (hW j)

/-- The constructed moment polynomial is nonzero under the finite node conditions. -/
theorem momentDeterminant_ne_zero {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ)
    (hp : AffineMomentDeterminant.PoleHypotheses poles)
    (hW : ∀ j : Fin h, W.eval (poleNodes poles j) ≠ 0) :
    AffineMomentDeterminant.momentDeterminant W poles ≠ 0 :=
  AffineMomentDeterminant.momentDeterminant_ne_zero W poles
    (slopeMatrix_det_ne_zero W poles hp hW)

/-- The constructed moment polynomial has exactly the matrix dimension as its degree. -/
theorem momentDeterminant_natDegree_eq {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ)
    (hp : AffineMomentDeterminant.PoleHypotheses poles)
    (hW : ∀ j : Fin h, W.eval (poleNodes poles j) ≠ 0) :
    (AffineMomentDeterminant.momentDeterminant W poles).natDegree = h :=
  AffineMomentDeterminant.momentDeterminant_natDegree_eq W poles
    (slopeMatrix_det_ne_zero W poles hp hW)

/-- The signed finite product is the actual leading coefficient. -/
theorem momentDeterminant_leadingCoeff_product {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ)
    (hp : AffineMomentDeterminant.PoleHypotheses poles)
    (hW : ∀ j : Fin h, W.eval (poleNodes poles j) ≠ 0) :
    (AffineMomentDeterminant.momentDeterminant W poles).leadingCoeff =
      (-1 : ℚ) ^ (h * (h - 1) / 2) *
        ∏ j : Fin h, (poles j : ℚ) ^ (6 : ℕ) * W.eval (poleNodes poles j) :=
  (AffineMomentDeterminant.momentDeterminant_leadingCoeff W poles
    (slopeMatrix_det_ne_zero W poles hp hW)).trans (slopeMatrix_det W poles hp)

/-- The magnitude used in canonical positive normalization is an explicit product. -/
theorem momentDeterminant_abs_leadingCoeff_product {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ)
    (hp : AffineMomentDeterminant.PoleHypotheses poles)
    (hW : ∀ j : Fin h, W.eval (poleNodes poles j) ≠ 0) :
    |(AffineMomentDeterminant.momentDeterminant W poles).leadingCoeff| =
      ∏ j : Fin h, (poles j : ℚ) ^ (6 : ℕ) * |W.eval (poleNodes poles j)| := by
  rw [momentDeterminant_leadingCoeff_product W poles hp hW]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro j _
  have hj : (0 : ℚ) ≤ (poles j : ℚ) := Nat.cast_nonneg (poles j)
  rw [abs_of_nonneg hj]

/-- Evaluate the prescribed numerator weight exactly at a negative squared pole. -/
theorem weightPolynomial_eval_poleNodes {h : ℕ}
    (zeroSet : Finset ℕ) (multiplicity : ℕ) (poles : Fin h → ℕ) (j : Fin h) :
    (AffineMomentDeterminant.weightPolynomial zeroSet multiplicity).eval
        (poleNodes poles j) =
      ∏ a ∈ zeroSet,
        ((a : ℚ) ^ (2 : ℕ) - (poles j : ℚ) ^ (2 : ℕ)) ^ multiplicity := by
  simp only [AffineMomentDeterminant.weightPolynomial, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    poleNodes]
  apply Finset.prod_congr rfl
  intro a _
  apply congrArg (fun x : ℚ => x ^ multiplicity)
  ring

/-- Separation of the natural numerator roots and poles proves all required values nonzero. -/
theorem weightPolynomial_eval_poleNodes_ne_zero {h : ℕ}
    (zeroSet : Finset ℕ) (multiplicity : ℕ) (poles : Fin h → ℕ)
    (hsep : ∀ j : Fin h, ∀ a ∈ zeroSet, a ≠ poles j) (j : Fin h) :
    (AffineMomentDeterminant.weightPolynomial zeroSet multiplicity).eval
      (poleNodes poles j) ≠ 0 := by
  rw [weightPolynomial_eval_poleNodes]
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  apply pow_ne_zero
  apply sub_ne_zero.mpr
  intro heq
  exact hsep j a ha (natCastSquare_injective heq)

/-- The actual numerator-weight determinant has exact degree under finite root separation. -/
theorem weightPolynomial_momentDeterminant_natDegree_eq {h : ℕ}
    (zeroSet : Finset ℕ) (multiplicity : ℕ) (poles : Fin h → ℕ)
    (hp : AffineMomentDeterminant.PoleHypotheses poles)
    (hsep : ∀ j : Fin h, ∀ a ∈ zeroSet, a ≠ poles j) :
    (AffineMomentDeterminant.momentDeterminant
      (AffineMomentDeterminant.weightPolynomial zeroSet multiplicity) poles).natDegree = h :=
  momentDeterminant_natDegree_eq
    (AffineMomentDeterminant.weightPolynomial zeroSet multiplicity) poles hp
      (weightPolynomial_eval_poleNodes_ne_zero zeroSet multiplicity poles hsep)

/-- The complete absolute leading-coefficient product for the prescribed finite weight. -/
theorem weightPolynomial_abs_leadingCoeff_product {h : ℕ}
    (zeroSet : Finset ℕ) (multiplicity : ℕ) (poles : Fin h → ℕ)
    (hp : AffineMomentDeterminant.PoleHypotheses poles)
    (hsep : ∀ j : Fin h, ∀ a ∈ zeroSet, a ≠ poles j) :
    |(AffineMomentDeterminant.momentDeterminant
      (AffineMomentDeterminant.weightPolynomial zeroSet multiplicity) poles).leadingCoeff| =
      ∏ j : Fin h, (poles j : ℚ) ^ (6 : ℕ) *
        ∏ a ∈ zeroSet,
          |(a : ℚ) ^ (2 : ℕ) - (poles j : ℚ) ^ (2 : ℕ)| ^ multiplicity := by
  rw [momentDeterminant_abs_leadingCoeff_product
    (AffineMomentDeterminant.weightPolynomial zeroSet multiplicity) poles hp
      (weightPolynomial_eval_poleNodes_ne_zero zeroSet multiplicity poles hsep)]
  apply Finset.prod_congr rfl
  intro j _
  rw [weightPolynomial_eval_poleNodes, Finset.abs_prod]
  simp only [abs_pow]

end Zeta7Spine.LeadingCoefficientBridge

