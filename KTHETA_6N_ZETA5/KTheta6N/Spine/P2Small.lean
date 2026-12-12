import KTheta6N.Spine.NextSmall
import KTheta6N.Spine.KThetaNormalizerMiddle

/-!
# Explicit small-prime matrix and pole reductions

Candidate source: this file has not been run through Lean locally.
It reduces the existing `EntryWitness` to an explicit scaled moment matrix
and records the exact remaining entry estimates. It does not prove those
estimates or the existence of a basis satisfying them.
-/

open Filter Polynomial
open scoped BigOperators

namespace KTheta.Phase2Small

noncomputable section

/-- Signed poles of the actual moment functional lie in [-8n, 8n]. -/
theorem signed_pole_bounds (n : ℕ) (r : ℤ) (hr : r ∈ Apery.PlK (8*n)) :
    -(8*n : ℤ) ≤ r ∧ r ≤ (8*n : ℤ) := by
  rw [Apery.PlK, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hr
  rcases hr with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · have hj' := Finset.mem_Icc.mp hj
    constructor <;> omega
  · have hj' := Finset.mem_Icc.mp hj
    constructor <;> omega

/-- The pullback poles are all nonzero, including when n is zero. -/
theorem signed_pole_ne_zero (n : ℕ) (r : ℤ) (hr : r ∈ Apery.PlK (8*n)) : r ≠ 0 := by
  rw [Apery.PlK, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hr
  rcases hr with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
    have hj' := Finset.mem_Icc.mp hj <;> omega

/-- Pole indices need no independent assumption for the actual denominator. -/
theorem signed_pole_index_le (n : ℕ) (r : ℤ) (hr : r ∈ Apery.PlK (8*n)) :
    Apery.dd r ≤ 34*n+2 := by
  rw [Apery.PlK, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hr
  rcases hr with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [Apery.dd_nat]
    have hj' := (Finset.mem_Icc.mp hj).2
    omega
  · rw [Apery.dd_neg (Finset.mem_Icc.mp hj).1]
    have hj' := (Finset.mem_Icc.mp hj).2
    omega

/-- Exact residue at every actual pole. This is an identity, not a p-adic
valuation estimate. -/
theorem signed_pole_residue (n : ℕ) (P : ℚ[X]) (r : ℤ)
    (hr : r ∈ Apery.PlK (8*n)) :
    Apery.resP (Apery.pull (8*n) P) (Apery.PlK (8*n)) r =
      -((r : ℚ)^4 / 2) *
        (P.eval (-(r : ℚ)^2) / (derivative (Apery.D (8*n))).eval (-(r : ℚ)^2)) :=
  Apery.resP_pull (8*n) P hr (signed_pole_ne_zero n r hr)

/-- The moment entry follows from polynomial-part and residue bounds; the
pole-index premise of the generic theorem is discharged for this family. -/
theorem actual_muX_depth_of_bounded_parts (n p : ℕ) [Fact p.Prime] (P : ℚ[X])
    (hdegree : (Apery.polyPart (Apery.pull (8*n) P) (Apery.PlK (8*n))).natDegree ≤ 34*n+1)
    (hvalues : ∀ m ≤ 34*n+1,
      Apery.VG p ((Apery.polyPart (Apery.pull (8*n) P) (Apery.PlK (8*n))).eval (m : ℚ))
        (-(2 * (Nat.log p (34*n+2) : ℚ))))
    (hresidue : ∀ r ∈ Apery.PlK (8*n),
      Apery.VG p (Apery.resP (Apery.pull (8*n) P) (Apery.PlK (8*n)) r)
        (-(Nat.log p (34*n+2) : ℚ))) :
    Apery.GV p (Apery.μX (8*n) P) (CustomSmallEntry.entryDepth n p) :=
  CustomSmallEntry.muX_depth_of_pullback_parts n p (8*n) P hdegree hvalues
    (signed_pole_index_le n) hresidue

/-- The moment matrix after a polynomial scaling of its rows. -/
def scaledMomentMatrix (n : ℕ) (E : Fin (6*n) → ℚ[X])
    (d : Fin (6*n) → ℚ[X]) : Matrix (Fin (6*n)) (Fin (6*n)) ℚ[X] :=
  Matrix.diagonal d *
    (Matrix.of fun a b => Apery.μX (8*n) (Family.D n ^ 5 * E a * E b))

/-- For a determinant-one polynomial basis, row scalings whose product is the
actual family scale give the exact `Family.F` determinant. This works also
for n = 0, provided the displayed product identity is supplied. -/
theorem scaledMomentMatrix_det (n : ℕ) (E : Fin (6*n) → ℚ[X])
    (d : Fin (6*n) → ℚ[X])
    (hE : ∀ a, (E a).natDegree < 6*n)
    (hU : (NormMiddle.coeffMatrix E).det = 1)
    (hscale : (∏ a, d a) = C (Family.scale n)) :
    (scaledMomentMatrix n E d).det = Family.F n := by
  classical
  rw [scaledMomentMatrix, Matrix.det_mul, Matrix.det_diagonal,
    NormMiddle.basis_det n E hE hU, hscale, Family.F]

/-- A concrete candidate for the matrix input, with its remaining arithmetic
entry estimates stated explicitly. -/
theorem entryWitness_of_scaled_basis
    (h : ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 108*p ≤ n →
      ∃ (E : Fin (6*n) → ℚ[X]) (d : Fin (6*n) → ℚ[X]),
        (∀ a, (E a).natDegree < 6*n) ∧
        (NormMiddle.coeffMatrix E).det = 1 ∧
        (∏ a, d a) = C (Family.scale n) ∧
        ∀ a b, Apery.GV p (scaledMomentMatrix n E d a b)
          (CustomSmallEntry.entryDepth n p)) :
    CustomSmallEntry.EntryWitness := by
  filter_upwards [h] with n hn
  intro p hp hcut
  obtain ⟨E, d, hE, hU, hscale, hentry⟩ := hn p hp hcut
  exact ⟨scaledMomentMatrix n E d, scaledMomentMatrix_det n E d hE hU hscale, hentry⟩

end
end KTheta.Phase2Small
