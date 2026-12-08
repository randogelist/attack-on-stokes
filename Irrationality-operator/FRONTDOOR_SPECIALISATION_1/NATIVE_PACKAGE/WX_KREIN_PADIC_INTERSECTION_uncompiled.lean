import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_PADIC_RESIDUE_MAP_uncompiled
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! WX02: the literal Krein-constraint subspace, its exact residue intersection,
and a height-controlled basis of that intersection.

The source-positive Gram property, source dimension estimate, and prime-local
row-density estimate are kept as distinct explicit inputs. The quantitative
intersection dimension is derived in Derived_uncompiled.lean; it is no longer
stored as an unexplained rank_lower field.
-/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation1

/-- The rational coefficient vectors satisfying the exact polynomial-shape
and first-h negative-Krein-moment constraints of the source construction. -/
def kreinConstraintSubspace (h : ℕ) : Submodule ℚ (Coeff h) where
  carrier := {v | PositiveKreinRow h v}
  zero_mem' := by
    change PositiveKreinRow h 0
    refine ⟨⟨(0 : Fin (4*h) → ℚ), ?_⟩, ?_⟩
    · intro r
      simp
    · intro m hm k
      simp
  add_mem' := by
    intro v w hv hw
    change PositiveKreinRow h v at hv
    change PositiveKreinRow h w at hw
    rcases hv with ⟨⟨qv, hqv⟩, hv⟩
    rcases hw with ⟨⟨qw, hqw⟩, hw⟩
    change PositiveKreinRow h (v + w)
    refine ⟨⟨qv + qw, ?_⟩, ?_⟩
    · intro r
      change v r + w r = _
      rw [hqv r, hqw r, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases H : r.val = 2*h+i.val+j.val <;>
        simp [H, Pi.add_apply, add_mul]
    · intro m hm k
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib,
        hv m hm k, hw m hm k, add_zero]
  smul_mem' := by
    intro c v hv
    change PositiveKreinRow h v at hv
    rcases hv with ⟨⟨q, hq⟩, hmom⟩
    change PositiveKreinRow h (c • v)
    refine ⟨⟨c • q, ?_⟩, ?_⟩
    · intro r
      change c * v r = _
      rw [hq r, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases H : r.val = 2*h+i.val+j.val <;>
        simp [H, Pi.smul_apply, smul_eq_mul, mul_assoc]
    · intro m hm k
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum, hmom m hm k, mul_zero]

@[simp]
theorem mem_kreinConstraintSubspace_iff (h : ℕ) (v : Coeff h) :
    v ∈ kreinConstraintSubspace h ↔ PositiveKreinRow h v :=
  Iff.rfl

/-- The residue operator is the exact rational matrix supplied by WX01,
viewed as a Q-linear map on the coefficient space. -/
def residueLinearMap (P : PrimeFamily) (W : WX_PADIC_RESIDUE_MAP P)
    (p : PrimeIndex P) (h : ℕ) :
    Coeff h →ₗ[ℚ] (Fin (W.rowCount p h) → ℚ) :=
  (W.residueMatrix p h).mulVecLin

/-- Exact rational kernel of the WX01 residue matrix. -/
def residueKernelSubspace (P : PrimeFamily) (W : WX_PADIC_RESIDUE_MAP P)
    (p : PrimeIndex P) (h : ℕ) : Submodule ℚ (Coeff h) :=
  LinearMap.ker (residueLinearMap P W p h)

/-- The literal WX02 intersection, before choosing a basis. -/
def kreinResidueIntersection (P : PrimeFamily) (W : WX_PADIC_RESIDUE_MAP P)
    (p : PrimeIndex P) (h : ℕ) : Submodule ℚ (Coeff h) :=
  kreinConstraintSubspace h ⊓ residueKernelSubspace P W p h

/-- The exact dimension of the intersection; this replaces a free dimension
parameter in the endpoint interface. -/
noncomputable def kreinResidueDimension (P : PrimeFamily)
    (W : WX_PADIC_RESIDUE_MAP P) (p : PrimeIndex P) (h : ℕ) : ℕ :=
  Module.finrank ℚ (kreinResidueIntersection P W p h)

/-- The matrix kernel and the original row-sum predicate are definitionally
the same rational kernel. -/
theorem residueKernel_iff_subspace (P : PrimeFamily)
    (W : WX_PADIC_RESIDUE_MAP P) (p : PrimeIndex P) (h : ℕ) (v : Coeff h) :
    residueKernel P W p h v ↔ v ∈ residueKernelSubspace P W p h := by
  constructor
  · intro hv
    change residueLinearMap P W p h v = 0
    funext i
    change (∑ j : Fin (7*h+1), W.residueMatrix p h i j * v j) = 0
    exact hv i
  · intro hv
    change residueLinearMap P W p h v = 0 at hv
    intro i
    exact congrFun hv i

/-- The source Beukers quadratic form on the actual monomial coefficient
space. This is kept separate from the negative-moment kernel predicate. -/
def beukersQuadraticEnergy (h : ℕ) (v : Coeff h) : ℝ :=
  ∑ i : Fin (7*h+1), ∑ j : Fin (7*h+1),
    (v i : ℝ) * beukersEntry zetaSeven i.val j.val * (v j : ℝ)

/-- WX02 data. rowDensity records the quantitative codimension margin
required from the prime-local residue construction. positive_dimension
and positive_gram are the two distinct source-side obligations. The
basis-height fields remain explicit because rational normalization alone
does not imply an integer polynomial-height bound. -/
structure WX_KREIN_PADIC_INTERSECTION (P : PrimeFamily)
    (W1 : WX_PADIC_RESIDUE_MAP P) where
  rowDensity : PrimeIndex P → ℝ
  rowDensity_pos : ∀ p, 0 < rowDensity p
  rowDensity_le_one : ∀ p, rowDensity p ≤ 1
  rowCount_bound : ∀ p, ∃ h0 : ℕ, ∀ h, h0 ≤ h →
    (W1.rowCount p h : ℝ) ≤ (1 - rowDensity p) * (h : ℝ)
  positive_dimension : ∀ h, h ≤ Module.finrank ℚ (kreinConstraintSubspace h)
  positive_gram : ∀ h (v : Coeff h), PositiveKreinRow h v → v ≠ 0 →
    0 < beukersQuadraticEnergy h v
  basisRow : ∀ p h, Fin (kreinResidueDimension P W1 p h) → Coeff h
  row_mem : ∀ p h i, PositiveKreinRow h (basisRow p h i) ∧
    residueKernel P W1 p h (basisRow p h i)
  independent : ∀ p h, LinearIndependent ℚ (basisRow p h)
  spans : ∀ p h (v : Coeff h), PositiveKreinRow h v →
    residueKernel P W1 p h v →
      ∃ a : Fin (kreinResidueDimension P W1 p h) → ℚ, ∀ j,
        v j = ∑ i : Fin (kreinResidueDimension P W1 p h), a i * basisRow p h i j
  /- Record actual rational coefficient heights. A polynomial bound on an
  integer basis is not justified by the source's positive-space theorem.
  Any stronger growth bound needed by a later estimate must be proved. -/
  heightBudget : PrimeIndex P → ℕ → ℕ
  height_bound : ∀ p h i j,
    (basisRow p h i j).num.natAbs ≤ heightBudget p h ∧
    (basisRow p h i j).den ≤ heightBudget p h

/-- The endpoint dimension is the actual finrank of the literal
Krein/residue intersection, not a separately postulated natural number. -/
noncomputable def WX_KREIN_PADIC_INTERSECTION.dimension
    {P : PrimeFamily} {W1 : WX_PADIC_RESIDUE_MAP P}
    (_W2 : WX_KREIN_PADIC_INTERSECTION P W1)
    (p : PrimeIndex P) (h : ℕ) : ℕ :=
  kreinResidueDimension P W1 p h

/-- Matrix whose rows are the selected height-controlled basis vectors
of the literal Krein/residue intersection. -/
def coefficientMatrix (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1) (p : PrimeIndex P) (h : ℕ) :
    Matrix (Fin (W2.dimension p h)) (Fin (7*h+1)) ℝ :=
  fun i j => (W2.basisRow p h i j : ℝ)

end NumberTheory.FrontdoorSpecialisation1
