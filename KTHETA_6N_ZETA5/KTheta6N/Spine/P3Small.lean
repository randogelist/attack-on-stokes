import KTheta6N.Spine.P2Small
import KTheta6N.Spine.P2Middle

/-!
# A concrete small-prime basis and symmetric determinant reduction

Candidate for external native Lean 4.33.0; no Lean execution was performed
here.  The monic basis is fully specified and works also for `n = 0`.

The explicit factorial product identity and the p-adic entries are still
separate hypotheses in `frozenSmall_of_concrete_entries`. In particular this
file does NOT assert or assume via an axiom the small coefficient endpoint.
-/

open Filter Polynomial
open scoped BigOperators

noncomputable section
namespace KTheta.Phase3Small

/-- Monic part of the integer-valued pullback basis. -/
def monicRow (i : ℕ) : ℚ[X] :=
  if i = 0 then 1 else X * Family.D (i-1)

theorem monicRow_monic (i : ℕ) : (monicRow i).Monic := by
  by_cases hi : i = 0
  · simp [monicRow, hi]
  · simp only [monicRow, hi, if_false, NormMiddle.D_eq]
    exact monic_X.mul (Apery.D_monic (i-1))

theorem monicRow_natDegree (i : ℕ) : (monicRow i).natDegree = i := by
  by_cases hi : i = 0
  · simp [monicRow, hi]
  · rw [monicRow, if_neg hi, NormMiddle.D_eq,
      natDegree_mul monic_X.ne_zero (Apery.D_monic (i-1)).ne_zero,
      natDegree_X, Apery.natDegree_D]
    omega

/-- The concrete rows have exactly the required degree and determinant one.
The `Fin 0` case is included: its coefficient determinant is the empty one. -/
theorem concrete_basis (n : ℕ) :
    (∀ i : Fin (6*n), (monicRow i.val).natDegree < 6*n) ∧
      (NormMiddle.coeffMatrix (fun i : Fin (6*n) => monicRow i.val)).det = 1 := by
  constructor
  · intro i
    rw [monicRow_natDegree]
    exact i.isLt
  · apply Phase2Middle.monic_coefficient_det
    · intro i
      exact monicRow_monic i.val
    · intro i
      exact monicRow_natDegree i.val

/-- The rational coefficient carrying the factorial normalization of `q_i`. -/
def rowCoefficient (i : ℕ) : ℚ :=
  if i = 0 then 1 else (-1 : ℚ)^i * 2 / (Nat.factorial (2*i) : ℚ)

/-- The actual triangular polynomial used in the pullback argument. -/
def q (i : ℕ) : ℚ[X] := C (rowCoefficient i) * monicRow i

/-- Scalar prefactor appearing in each entry of the normalized matrix. -/
def entryScale (n : ℕ) : ℚ :=
  (Nat.factorial (8*n) : ℚ)^2 / (Nat.factorial n : ℚ)^10

/-- The concrete symmetric scaling; diagonals put one `q_i` coefficient on
each side. -/
def concreteMatrix (n : ℕ) : Matrix (Fin (6*n)) (Fin (6*n)) ℚ[X] :=
  Matrix.diagonal (fun i => C (entryScale n * rowCoefficient i.val)) *
    (Matrix.of fun i j => Apery.μX (8*n)
      (Family.D n ^ 5 * monicRow i.val * monicRow j.val)) *
  Matrix.diagonal (fun j => C (rowCoefficient j.val))

/-- The concrete determinant equals the frozen `F` once the displayed exact
factorial-product identity is proved. -/
theorem concreteMatrix_det (n : ℕ)
    (hscale : (∏ i : Fin (6*n), C (entryScale n * rowCoefficient i.val)) *
        (∏ i : Fin (6*n), C (rowCoefficient i.val)) = C (Family.scale n)) :
    (concreteMatrix n).det = Family.F n := by
  have hb := concrete_basis n
  calc
    (concreteMatrix n).det =
        ((∏ i : Fin (6*n), C (entryScale n * rowCoefficient i.val)) *
          (∏ i : Fin (6*n), C (rowCoefficient i.val))) * Family.delta n := by
            simp only [concreteMatrix, Matrix.det_mul, Matrix.det_diagonal,
              NormMiddle.basis_det n _ hb.1 hb.2] <;> ring
    _ = Family.F n := by rw [hscale, Family.F]

/-- This is the remaining explicit small-prime arithmetic input.  In
particular it asserts the factorial product identity and bounds on the
entries of the specified matrix, not an existential choice of a matrix. -/
def ConcreteEntryBounds : Prop :=
  (∀ n : ℕ,
    (∏ i : Fin (6*n), C (entryScale n * rowCoefficient i.val)) *
      (∏ i : Fin (6*n), C (rowCoefficient i.val)) = C (Family.scale n)) ∧
  (∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 108*p ≤ n →
    ∀ i j, Apery.GV p (concreteMatrix n i j)
      (CustomSmallEntry.entryDepth n p))

/-- The previously named small-coefficient premise follows from the explicit
factorial identity and concrete matrix-entry bounds, which remain open here. -/
theorem frozenSmall_of_concrete_entries (h : ConcreteEntryBounds) :
    CustomSmall.FrozenSmallCoefficientBound := by
  apply CustomSmallEntry.frozenSmall_of_entryWitness
  filter_upwards [h.2] with n hn
  intro p hp hcut
  exact ⟨concreteMatrix n, concreteMatrix_det n (h.1 n), hn p hp hcut⟩

end KTheta.Phase3Small
end
