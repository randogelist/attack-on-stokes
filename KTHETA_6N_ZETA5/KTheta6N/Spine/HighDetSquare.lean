import KTheta6N.Spine.DetRegroup

/-!
# Square weighted Vandermonde determinant: exact p-adic gains

This module handles an arbitrary number of selected nodes, in the square
weighted Vandermonde case.  It proves both an exact determinant identity and
its coefficientwise valuation consequence, including arbitrary integral or
nonintegral row multipliers supplied with explicit valuation bounds.

It is only one edge towards the full determinant expansion of a matrix with
an additive background: the general subset/minor expansion and generalized
Vandermonde factors are not asserted here.  Candidate for external Lean and
axiom audit. No local Lean execution has been performed.
-/

open Finset Polynomial
open scoped BigOperators

namespace KTheta.HighDetSquare
noncomputable section

/-- Row scaling factors out of any square determinant. -/
theorem det_row_scale {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (d : ι → R) (M : Matrix ι ι R) :
    (Matrix.diagonal d * M).det = (∏ i, d i) * M.det := by
  rw [Matrix.det_mul, Matrix.det_diagonal]

/-- A full square weighted Gram determinant factors into the product of all
weights and two actual Vandermonde determinants. No positivity or inverse is
used, and the equality holds over an arbitrary commutative ring. -/
theorem det_weighted_vandermonde {R : Type*} [CommRing R]
    (m : ℕ) (z w : Fin m → R) :
    (Matrix.vandermonde z * Matrix.diagonal w *
      (Matrix.vandermonde z).transpose).det =
      ((Matrix.vandermonde z).det * (∏ i, w i)) *
        (Matrix.vandermonde z).det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]

/-- A Vandermonde determinant gains the sum of the available coefficientwise
p-adic depths of all of its differences. The nodes are polynomial-valued,
so this remains valid over the coefficient ring used for the actual pencil. -/
theorem vandermonde_depth (p m : ℕ) [Fact p.Prime]
    (z : Fin m → ℚ[X]) (r : Fin m → Fin m → ℚ)
    (hcollision : ∀ i j, i < j → Apery.GV p (z j - z i) (r i j)) :
    Apery.GV p (Matrix.vandermonde z).det
      (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j) := by
  rw [Matrix.det_vandermonde]
  apply Apery.GV.prod Finset.univ
  intro i hi
  apply Apery.GV.prod (Finset.Ioi i)
  intro j hj
  exact hcollision i j (Finset.mem_Ioi.mp hj)

/-- Both Vandermonde factors contribute their complete collision depth in
an arbitrary finite square weighted Gram determinant. The weights need not
be integral; each has its own explicit lower depth. -/
theorem weighted_vandermonde_depth (p m : ℕ) [Fact p.Prime]
    (z w : Fin m → ℚ[X]) (rwgt : Fin m → ℚ)
    (r : Fin m → Fin m → ℚ)
    (hweights : ∀ i, Apery.GV p (w i) (rwgt i))
    (hcollision : ∀ i j, i < j → Apery.GV p (z j - z i) (r i j)) :
    Apery.GV p
      (Matrix.vandermonde z * Matrix.diagonal w *
        (Matrix.vandermonde z).transpose).det
      (((∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j) + ∑ i, rwgt i) +
        ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j) := by
  have hw : Apery.GV p (∏ i, w i) (∑ i, rwgt i) := by
    apply Apery.GV.prod Finset.univ
    intro i hi
    exact hweights i
  have hv := vandermonde_depth p m z r hcollision
  rw [det_weighted_vandermonde]
  exact (hv.mul hw).mul hv

/-- Row scaling preserves both collision gains.  In a later application,
`d` can encode the actual quotient-corner row factors. -/
theorem row_scaled_weighted_vandermonde_depth (p m : ℕ) [Fact p.Prime]
    (z w d : Fin m → ℚ[X]) (rwgt rd : Fin m → ℚ)
    (r : Fin m → Fin m → ℚ)
    (hweights : ∀ i, Apery.GV p (w i) (rwgt i))
    (hrows : ∀ i, Apery.GV p (d i) (rd i))
    (hcollision : ∀ i j, i < j → Apery.GV p (z j - z i) (r i j)) :
    Apery.GV p
      (Matrix.diagonal d * (Matrix.vandermonde z * Matrix.diagonal w *
        (Matrix.vandermonde z).transpose)).det
      ((∑ i, rd i) +
        (((∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j) + ∑ i, rwgt i) +
          ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j)) := by
  have hd : Apery.GV p (∏ i, d i) (∑ i, rd i) := by
    apply Apery.GV.prod Finset.univ
    intro i hi
    exact hrows i
  have hg := weighted_vandermonde_depth p m z w rwgt r hweights hcollision
  rw [det_row_scale]
  exact hd.mul hg

/-- The same arbitrary-size bound instantiated with the actual KTheta pole
nodes and actual pole weights.  Repetitions of `a` are permitted: a supplied
zero-safe collision bound covers those cases. -/
theorem actual_pole_vandermonde_depth (n p m : ℕ) [Fact p.Prime]
    (a : Fin m → ℕ) (rwgt : Fin m → ℚ) (r : Fin m → Fin m → ℚ)
    (hweights : ∀ i,
      Apery.GV p (HighRankOne.poleWeight n (a i)) (rwgt i))
    (hcollision : ∀ i j, i < j →
      Apery.VG p (Family.node (a j) - Family.node (a i)) (r i j)) :
    Apery.GV p
      (Matrix.vandermonde (fun i : Fin m => C (Family.node (a i))) *
        Matrix.diagonal (fun i => HighRankOne.poleWeight n (a i)) *
        (Matrix.vandermonde (fun i : Fin m => C (Family.node (a i)))).transpose).det
      (((∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j) + ∑ i, rwgt i) +
        ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j) := by
  apply weighted_vandermonde_depth p m
    (fun i => C (Family.node (a i)))
    (fun i => HighRankOne.poleWeight n (a i)) rwgt r hweights
  intro i j hij
  rw [← Polynomial.C_sub]
  exact Apery.GV.C (hcollision i j hij)

end
end KTheta.HighDetSquare
