import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# A3 — Finite Gram and Riesz representation

The quadratic identity is the core. Positive weights alone give only
positive semidefiniteness. Strict positive definiteness additionally
requires injectivity of the feature map on the coefficient space.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A3

def gramMatrix {ι κ : Type*} [Fintype κ]
    (w : κ → ℝ) (v : ι → κ → ℝ) (s : Finset κ) :
    Matrix ι ι ℝ :=
  fun i j => ∑ k ∈ s, w k * v i k * v j k

def featureQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ℝ) (v : ι → κ → ℝ) (s : Finset κ)
    (c : ι → ℝ) : ℝ :=
  ∑ k ∈ s, w k * (∑ i, c i * v i k) ^ 2

def gramQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ℝ) (v : ι → κ → ℝ) (s : Finset κ)
    (c : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * gramMatrix w v s i j * c j

def GramExpansionIdentity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ℝ) (v : ι → κ → ℝ) (s : Finset κ) : Prop :=
  ∀ c : ι → ℝ, gramQuadratic w v s c = featureQuadratic w v s c

def FeatureInjectiveOnSupport {ι κ : Type*} [Fintype ι]
    (v : ι → κ → ℝ) (s : Finset κ) : Prop :=
  ∀ c : ι → ℝ,
    (∀ k ∈ s, (∑ i, c i * v i k) = 0) → ∀ i, c i = 0

def StrictWeightOnSupport {κ : Type*} (w : κ → ℝ) (s : Finset κ) : Prop :=
  ∀ k ∈ s, 0 < w k

structure RieszCoordinateData (d : ℕ) where
  gram : Matrix (Fin d) (Fin d) ℝ
  positiveDefinite : gram.PosDef
  target : Fin d → ℝ

/-- The unique coefficient vector solving the finite Gram system. -/
def rieszCoefficients {d : ℕ} (D : RieszCoordinateData d) :
    Fin d → ℝ :=
  D.gram⁻¹.mulVec D.target

theorem gram_expansion {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ℝ) (v : ι → κ → ℝ) (s : Finset κ) :
    GramExpansionIdentity w v s := by
  intro c
  simp only [gramQuadratic, gramMatrix, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  simp only [featureQuadratic, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gram_dot {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ℝ) (v : ι → κ → ℝ) (s : Finset κ) (c : ι → ℝ) :
    dotProduct (star c) ((gramMatrix w v s).mulVec c) = featureQuadratic w v s c := by
  rw [← gram_expansion w v s c]
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial,
    Finset.mul_sum, gramQuadratic, mul_assoc]

/-- With strict weights, degeneracy is exactly a nontrivial feature relation. -/
theorem gram_posDef_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {w : κ → ℝ} (v : ι → κ → ℝ) {s : Finset κ} (hw : StrictWeightOnSupport w s) :
    (gramMatrix w v s).PosDef ↔ FeatureInjectiveOnSupport v s := by
  classical
  constructor
  · intro h c hc
    have hc0 : c = 0 := by
      by_contra hn
      have hp := h.dotProduct_mulVec_pos hn
      rw [gram_dot] at hp
      have hz : featureQuadratic w v s c = 0 := by
        unfold featureQuadratic
        apply Finset.sum_eq_zero
        intro k hk
        rw [hc k hk, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      exact (ne_of_gt hp) hz
    intro i
    exact congrFun hc0 i
  · intro hinj
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      unfold gramMatrix
      apply Finset.sum_congr rfl
      intro k _
      ring
    · intro c hn
      rw [gram_dot]
      have hsome : ∃ k ∈ s, (∑ i, c i * v i k) ≠ 0 := by
        by_contra h
        apply hn
        apply funext
        apply hinj c
        intro k hk
        by_contra hne
        exact h ⟨k, hk, hne⟩
      obtain ⟨k, hk, hne⟩ := hsome
      unfold featureQuadratic
      apply Finset.sum_pos'
      · intro j hj
        exact mul_nonneg (hw j hj).le (sq_nonneg _)
      · exact ⟨k, hk, mul_pos (hw k hk) ((sq_nonneg _).lt_of_ne (pow_ne_zero 2 hne).symm)⟩

theorem rieszCoefficients_spec {d : ℕ} (D : RieszCoordinateData d) :
    D.gram.mulVec (rieszCoefficients D) = D.target := by
  letI := D.positiveDefinite.isUnit.invertible
  rw [rieszCoefficients, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
    Matrix.one_mulVec]

theorem riesz_existsUnique {d : ℕ} (D : RieszCoordinateData d) :
    ∃! c, D.gram.mulVec c = D.target := by
  refine ⟨rieszCoefficients D, rieszCoefficients_spec D, ?_⟩
  intro c hc
  exact (Matrix.mulVec_injective_iff_isUnit.mpr D.positiveDefinite.isUnit)
    (hc.trans (rieszCoefficients_spec D).symm)

end Secondgen.Foundations.A3
