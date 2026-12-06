import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# E08: weighted-power Hankel determinants and residue cancellation

The weighted-power Hankel matrix factors as `V.transpose * diagonal w * V`,
where `V` is the Vandermonde matrix of the supplied rational nodes. This
gives its exact determinant and a nonsingularity criterion.

For the residue weights `b j / product_(l != j) (z j - z l)`, every squared
Vandermonde factor cancels. The remaining determinant is the product of
the numerators times `(-1)^(h*(h-1)/2)`. The finite-pair product and its
sign are proved explicitly, including the empty-node case.

This is an independent Mathlib-only edge. It does not import the moment
determinant or Lagrange-remainder edges and does not assert an analytic
positivity result. Prepared source and static inspection are distinct
from a native work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace Zeta7Spine.WeightedVandermonde

/-- The finite weighted-power Hankel matrix. -/
def weightedHankel {h : ℕ} (z w : Fin h → ℚ) :
    Matrix (Fin h) (Fin h) ℚ :=
  fun i l => ∑ j : Fin h, w j * (z j) ^ (i.val + l.val)

/-- The cofactor denominator at a node, with its exact ordered sign. -/
def nodeDenominator {h : ℕ} (z : Fin h → ℚ) (j : Fin h) : ℚ :=
  ∏ l ∈ Finset.univ.erase j, (z j - z l)

/-- The explicit residue weights for arbitrary rational numerators. -/
def residueWeights {h : ℕ} (z b : Fin h → ℚ) : Fin h → ℚ :=
  fun j => b j / nodeDenominator z j

/-- The Hankel matrix is a Vandermonde product with a diagonal weight matrix. -/
theorem weightedHankel_eq_vandermonde {h : ℕ} (z w : Fin h → ℚ) :
    weightedHankel z w =
      (Matrix.vandermonde z).transpose * Matrix.diagonal w *
        Matrix.vandermonde z := by
  ext i l
  change (∑ j : Fin h, w j * (z j) ^ (i.val + l.val)) = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

/-- The exact determinant separates the node geometry from the weight product. -/
theorem det_weightedHankel {h : ℕ} (z w : Fin h → ℚ) :
    (weightedHankel z w).det =
      (Matrix.vandermonde z).det ^ (2 : ℕ) * ∏ j : Fin h, w j := by
  rw [weightedHankel_eq_vandermonde, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  ring

/-- Distinct nodes and nonzero weights make the Hankel determinant nonzero. -/
theorem det_weightedHankel_ne_zero {h : ℕ} (z w : Fin h → ℚ)
    (hz : Function.Injective z) (hw : ∀ j : Fin h, w j ≠ 0) :
    (weightedHankel z w).det ≠ 0 := by
  rw [det_weightedHankel]
  exact mul_ne_zero
    (pow_ne_zero 2 (Matrix.det_vandermonde_ne_zero_iff.mpr hz))
    (Finset.prod_ne_zero_iff.mpr (fun j _ => hw j))

/-- Distinct nodes make each explicit residue denominator nonzero. -/
theorem nodeDenominator_ne_zero {h : ℕ}
    (z : Fin h → ℚ) (hz : Function.Injective z) (j : Fin h) :
    nodeDenominator z j ≠ 0 := by
  unfold nodeDenominator
  apply Finset.prod_ne_zero_iff.mpr
  intro l hl
  apply sub_ne_zero.mpr
  intro heq
  exact (Finset.mem_erase.mp hl).1 (hz heq).symm

/-- Count each unordered pair of indices exactly once. -/
private theorem sum_card_Ioi (h : ℕ) :
    (∑ i : Fin h, (Finset.Ioi i).card) = h * (h - 1) / 2 := by
  have hIoi (i : Fin h) :
      Finset.Ioi i = Finset.univ.filter (fun j : Fin h => i < j) := by
    ext j
    simp
  have hsum : (∑ i : Fin h, (Finset.Ioi i).card) =
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin h × Fin h => p.1 < p.2)).card := by
    simp only [hIoi, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  calc
    (∑ i : Fin h, (Finset.Ioi i).card) =
        ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin h × Fin h => p.1 < p.2)).card := hsum
    _ = h * (h - 1) / 2 := by
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.choose_two_right] using
        (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin h))))

/-- Pair the two ordered differences for every unordered pair of nodes. -/
theorem prod_nodeDenominator {h : ℕ} (z : Fin h → ℚ) :
    (∏ j : Fin h, nodeDenominator z j) =
      (-1 : ℚ) ^ (h * (h - 1) / 2) *
        (Matrix.vandermonde z).det ^ (2 : ℕ) := by
  have hcompl (i : Fin h) :
      ({i} : Finset (Fin h))ᶜ = Finset.univ.erase i := by
    ext j
    simp
  have hpair := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag
    (fun i j : Fin h => z j - z i)
  have hsign : (∏ i : Fin h, ∏ j ∈ Finset.Ioi i, (-1 : ℚ)) =
      (-1 : ℚ) ^ (h * (h - 1) / 2) := by
    simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_card_Ioi]
  have hsquare :
      (∏ i : Fin h, ∏ j ∈ Finset.Ioi i, (z j - z i) ^ (2 : ℕ)) =
        (Matrix.vandermonde z).det ^ (2 : ℕ) := by
    rw [Matrix.det_vandermonde]
    simp only [Finset.prod_pow]
  calc
    (∏ j : Fin h, nodeDenominator z j) =
        ∏ i : Fin h, ∏ j ∈ Finset.Ioi i, (z i - z j) * (z j - z i) := by
      simpa only [hcompl, nodeDenominator] using hpair.symm
    _ = ∏ i : Fin h, ∏ j ∈ Finset.Ioi i,
        (-1 : ℚ) * (z j - z i) ^ (2 : ℕ) := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      ring
    _ = (∏ i : Fin h, ∏ j ∈ Finset.Ioi i, (-1 : ℚ)) *
        (∏ i : Fin h, ∏ j ∈ Finset.Ioi i, (z j - z i) ^ (2 : ℕ)) := by
      simp only [Finset.prod_mul_distrib]
    _ = (-1 : ℚ) ^ (h * (h - 1) / 2) *
        (Matrix.vandermonde z).det ^ (2 : ℕ) := by
      rw [hsign, hsquare]

/-- The exact cancellation formula for residue-weighted power moments. -/
theorem det_residueWeightedHankel {h : ℕ} (z b : Fin h → ℚ)
    (hz : Function.Injective z) :
    (weightedHankel z (residueWeights z b)).det =
      (-1 : ℚ) ^ (h * (h - 1) / 2) * ∏ j : Fin h, b j := by
  have hV : (Matrix.vandermonde z).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hsign_ne_zero : (-1 : ℚ) ^ (h * (h - 1) / 2) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have hsign_mul :
      (-1 : ℚ) ^ (h * (h - 1) / 2) *
        (-1 : ℚ) ^ (h * (h - 1) / 2) = 1 := by
    calc
      (-1 : ℚ) ^ (h * (h - 1) / 2) *
          (-1 : ℚ) ^ (h * (h - 1) / 2) =
          (-1 : ℚ) ^ (2 * (h * (h - 1) / 2)) := by
        rw [two_mul, pow_add]
      _ = 1 := by
        rw [pow_mul]
        norm_num
  rw [det_weightedHankel]
  simp only [residueWeights, Finset.prod_div_distrib]
  rw [prod_nodeDenominator, ← mul_div_assoc]
  apply (div_eq_iff (mul_ne_zero hsign_ne_zero (pow_ne_zero 2 hV))).mpr
  calc
    (Matrix.vandermonde z).det ^ (2 : ℕ) * (∏ j : Fin h, b j) =
        ((-1 : ℚ) ^ (h * (h - 1) / 2) *
          (-1 : ℚ) ^ (h * (h - 1) / 2)) *
            ((Matrix.vandermonde z).det ^ (2 : ℕ) * (∏ j : Fin h, b j)) := by
      rw [hsign_mul, one_mul]
    _ = ((-1 : ℚ) ^ (h * (h - 1) / 2) * (∏ j : Fin h, b j)) *
        ((-1 : ℚ) ^ (h * (h - 1) / 2) *
          (Matrix.vandermonde z).det ^ (2 : ℕ)) := by
      ring

/-- Nonzero residue numerators suffice for nonsingularity at distinct nodes. -/
theorem det_residueWeightedHankel_ne_zero {h : ℕ} (z b : Fin h → ℚ)
    (hz : Function.Injective z) (hb : ∀ j : Fin h, b j ≠ 0) :
    (weightedHankel z (residueWeights z b)).det ≠ 0 := by
  apply det_weightedHankel_ne_zero z (residueWeights z b) hz
  intro j
  exact div_ne_zero (hb j) (nodeDenominator_ne_zero z hz j)

end Zeta7Spine.WeightedVandermonde
