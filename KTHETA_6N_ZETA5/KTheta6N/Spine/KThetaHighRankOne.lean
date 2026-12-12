import KTheta6N.Spine.KThetaHighQuotientMoments

/-!
Exact matrix structure of the retained-pole pencil. This candidate isolates
the rank-one contributions used in a later determinant expansion. It does
not assert any high-band valuation bound. No Lean run or audit was performed.
-/

open Polynomial Finset
open scoped BigOperators
namespace KTheta.HighRankOne
noncomputable section

/-- The quotient contribution to the concrete Hankel pencil. -/
def quotientMatrix (n : ℕ) : Matrix (Fin (6*n)) (Fin (6*n)) ℚ[X] :=
  Matrix.of fun i j => C (Family.polyMoment (Family.quotient n (i.val+j.val)))

/-- The geometric vector associated with one actual retained pole. -/
def poleVector (a : ℕ) {h : ℕ} (i : Fin h) : ℚ[X] :=
  C (Family.node a ^ i.val)

/-- The scalar multiplying the pole's symmetric outer product. -/
def poleWeight (n a : ℕ) : ℚ[X] :=
  C (Family.residue n a) * Apery.poleValue a

/-- Each summand of the actual pencil is a scalar multiple of a symmetric
outer product. -/
def poleMatrix (n a : ℕ) : Matrix (Fin (6*n)) (Fin (6*n)) ℚ[X] :=
  Matrix.of fun i j => poleWeight n a * poleVector a i * poleVector a j

/-- Entrywise equality with the previously audited pole term. -/
theorem poleMatrix_entry (n a : ℕ) (i j : Fin (6*n)) :
    poleMatrix n a i j = TailPoleSum.poleTerm n a (i.val+j.val) := by
  simp only [poleMatrix, Matrix.of_apply, poleWeight, poleVector,
    TailPoleSum.poleTerm, pow_add, Polynomial.C_mul]
  ring

/-- Every two-by-two minor of each concrete pole summand vanishes. -/
theorem poleMatrix_minor (n a : ℕ) (i j k l : Fin (6*n)) :
    poleMatrix n a i j * poleMatrix n a k l -
      poleMatrix n a i l * poleMatrix n a k j = 0 := by
  simp only [poleMatrix, Matrix.of_apply]
  ring

/-- The actual frozen pencil is the quotient matrix plus the finite sum of
its actual rank-one pole matrices. -/
theorem pencil_eq_quotient_add_poles (n : ℕ) :
    Family.pencil n = quotientMatrix n + ∑ a ∈ Family.poles n, poleMatrix n a := by
  classical
  apply Matrix.ext
  intro i j
  have hsum (s : Finset ℕ) :
      (∑ a ∈ s, poleMatrix n a) i j = ∑ a ∈ s, poleMatrix n a i j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]
  have hentries : (∑ a ∈ Family.poles n, poleMatrix n a) i j =
      ∑ a ∈ Family.poles n, TailPoleSum.poleTerm n a (i.val+j.val) := by
    rw [hsum]
    apply Finset.sum_congr rfl
    intro a ha
    exact poleMatrix_entry n a i j
  simp only [Matrix.add_apply, quotientMatrix, Matrix.of_apply]
  rw [TailAssembly.pencil_eq_pole_sum]
  rw [hentries]

/-- Every two actual geometric pole vectors have the usual two-node
Vandermonde factor. The quotient is explicit and no primality is used. -/
theorem two_node_minor_factor (a b : ℕ) {h : ℕ} (i j : Fin h)
    (hij : i.val ≤ j.val) :
    poleVector a i * poleVector b j - poleVector a j * poleVector b i =
      C (Family.node a ^ i.val * Family.node b ^ i.val) *
        (C (Family.node b ^ (j.val-i.val)) - C (Family.node a ^ (j.val-i.val))) := by
  simp only [poleVector, ← Polynomial.C_mul, ← Polynomial.C_sub]
  have he : i.val + (j.val-i.val) = j.val := Nat.add_sub_of_le hij
  have ha : Family.node a ^ j.val =
      Family.node a ^ i.val * Family.node a ^ (j.val-i.val) := by
    simpa only [he] using (pow_add (Family.node a) i.val (j.val-i.val))
  have hb : Family.node b ^ j.val =
      Family.node b ^ i.val * Family.node b ^ (j.val-i.val) := by
    simpa only [he] using (pow_add (Family.node b) i.val (j.val-i.val))
  rw [ha, hb]
  ring

end
end KTheta.HighRankOne
