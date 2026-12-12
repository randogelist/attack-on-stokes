import KTheta6N.Spine.FifthHighVandermonde
import KTheta6N.Spine.KThetaHighRankOne

/-!
# Generalized square pole minors and two Vandermonde gains

For exactly m selected pole summands and an m-by-m selection of arbitrary
rows and columns, the actual weighted pole matrix is a product of two
generalized alternants and the selected pole weights.  The p-adic theorem
uses explicit integral power-reduction certificates for each alternant.
It does not decompose a larger collection of poles into such square terms,
expand a determinant with a background, or prove the high-prime budget.
Candidate only: external Lean compilation and axiom audit are required.
-/

open Finset Polynomial
open scoped BigOperators
namespace KTheta.HighDetBridge
noncomputable section

/-- Weighted square moment matrix with arbitrary row and column exponents. -/
def generalizedGram {R : Type*} [CommRing R] (m : ℕ)
    (x w : Fin m → R) (er ec : Fin m → ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => ∑ k : Fin m, w k * x k ^ er i * x k ^ ec j

/-- The two generalized alternants and the diagonal weights factor the
whole selected square matrix over any commutative coefficient ring. -/
theorem generalizedGram_matrix {R : Type*} [CommRing R] (m : ℕ)
    (x w : Fin m → R) (er ec : Fin m → ℕ) :
    generalizedGram m x w er ec =
      (Matrix.of (fun k i => x k ^ er i)).transpose * Matrix.diagonal w *
        Matrix.of (fun k j => x k ^ ec j) := by
  ext i j
  simp only [generalizedGram, Matrix.of_apply]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply]
  ring

/-- Exact generalized square pole-minor determinant identity. -/
theorem generalizedGram_det {R : Type*} [CommRing R] (m : ℕ)
    (x w : Fin m → R) (er ec : Fin m → ℕ) :
    (generalizedGram m x w er ec).det =
      (FifthHighVandermonde.alternant m x er * ∏ k, w k) *
        FifthHighVandermonde.alternant m x ec := by
  rw [generalizedGram_matrix, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  rfl

/-- With two integral power-reduction certificates, the arbitrary row and
column alternants each contribute all stated node-collision depths. -/
theorem generalizedGram_depth (p m : ℕ) [Fact p.Prime]
    (x w : Fin m → ℚ[X]) (er ec : Fin m → ℕ)
    (Hrow Hcol : Matrix (Fin m) (Fin m) ℚ[X])
    (rwgt : Fin m → ℚ) (r : Fin m → Fin m → ℚ)
    (hweights : ∀ k, Apery.GV p (w k) (rwgt k))
    (hrowIntegral : ∀ i j, Apery.GV p (Hrow i j) 0)
    (hcolIntegral : ∀ i j, Apery.GV p (Hcol i j) 0)
    (hrowCert : ∀ i j, x i ^ er j = ∑ k : Fin m, x i ^ k.val * Hrow k j)
    (hcolCert : ∀ i j, x i ^ ec j = ∑ k : Fin m, x i ^ k.val * Hcol k j)
    (hcollision : ∀ i j, i < j → Apery.GV p (x j-x i) (r i j)) :
    Apery.GV p (generalizedGram m x w er ec).det
      (((∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j) + ∑ k, rwgt k) +
        ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j) := by
  have hr := FifthHighVandermonde.certificate_alternant_depth p m x er Hrow r
    hrowIntegral hrowCert hcollision
  have hc := FifthHighVandermonde.certificate_alternant_depth p m x ec Hcol r
    hcolIntegral hcolCert hcollision
  have hw : Apery.GV p (∏ k, w k) (∑ k, rwgt k) := by
    apply Apery.GV.prod Finset.univ
    intro k hk
    exact hweights k
  rw [generalizedGram_det]
  exact (hr.mul hw).mul hc

/-- The actual pole contribution restricted to arbitrary selected rows,
columns, and exactly m indexed pole summands. Repeated labels are allowed. -/
def actualPoleSquare (n m : ℕ) (a : Fin m → ℕ)
    (rows cols : Fin m → Fin (6*n)) : Matrix (Fin m) (Fin m) ℚ[X] :=
  Matrix.of fun i j => ∑ k : Fin m, HighRankOne.poleMatrix n (a k) (rows i) (cols j)

/-- The actual selected pole square is the generalized moment matrix with
the frozen node and pole-weight functions. -/
theorem actualPoleSquare_eq_gram (n m : ℕ) (a : Fin m → ℕ)
    (rows cols : Fin m → Fin (6*n)) :
    actualPoleSquare n m a rows cols =
      generalizedGram m (fun k => C (Family.node (a k)))
        (fun k => HighRankOne.poleWeight n (a k))
        (fun i => (rows i).val) (fun j => (cols j).val) := by
  apply Matrix.ext
  intro i j
  simp only [actualPoleSquare, generalizedGram, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [HighRankOne.poleMatrix, HighRankOne.poleVector, Matrix.of_apply, map_pow]

/-- Explicit two-alternant lower depth for the actual selected square pole
contribution. This leaves its reduction certificates, weights and collision
depths as explicit hypotheses. -/
theorem actualPoleSquare_depth (n p m : ℕ) [Fact p.Prime]
    (a : Fin m → ℕ) (rows cols : Fin m → Fin (6*n))
    (Hrow Hcol : Matrix (Fin m) (Fin m) ℚ[X])
    (rwgt : Fin m → ℚ) (r : Fin m → Fin m → ℚ)
    (hweights : ∀ k, Apery.GV p (HighRankOne.poleWeight n (a k)) (rwgt k))
    (hrowIntegral : ∀ i j, Apery.GV p (Hrow i j) 0)
    (hcolIntegral : ∀ i j, Apery.GV p (Hcol i j) 0)
    (hrowCert : ∀ i j, C (Family.node (a i)) ^ (rows j).val =
      ∑ k : Fin m, C (Family.node (a i)) ^ k.val * Hrow k j)
    (hcolCert : ∀ i j, C (Family.node (a i)) ^ (cols j).val =
      ∑ k : Fin m, C (Family.node (a i)) ^ k.val * Hcol k j)
    (hcollision : ∀ i j, i < j →
      Apery.VG p (Family.node (a j)-Family.node (a i)) (r i j)) :
    Apery.GV p (actualPoleSquare n m a rows cols).det
      (((∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j) + ∑ k, rwgt k) +
        ∑ i : Fin m, ∑ j ∈ Finset.Ioi i, r i j) := by
  rw [actualPoleSquare_eq_gram]
  apply generalizedGram_depth p m _ _ _ _ Hrow Hcol rwgt r
    hweights hrowIntegral hcolIntegral hrowCert hcolCert
  intro i j hij
  rw [← Polynomial.C_sub]
  exact Apery.GV.C (hcollision i j hij)

end
end KTheta.HighDetBridge
