import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A3 — Finite Gram and Riesz coordinate interface

The generic finite weighted Gram kernel is separated from its
application to the GP feature system. Positive definiteness requires
positive weights and injectivity of the finite feature map.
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

/-- The finite matrix quadratic equals the feature-map sum of squares. -/
def GramExpansionIdentity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ℝ) (v : ι → κ → ℝ) (s : Finset κ) : Prop :=
  ∀ c : ι → ℝ, gramQuadratic w v s c = featureQuadratic w v s c

/-- Injectivity of the weighted feature map on the finite support. -/
def FeatureInjectiveOnSupport {ι κ : Type*} [Fintype ι]
    (v : ι → κ → ℝ) (s : Finset κ) : Prop :=
  ∀ c : ι → ℝ,
    (∀ k ∈ s, (∑ i, c i * v i k) = 0) → ∀ i, c i = 0

/-- Nonnegative weights imply nonnegativity of the feature quadratic. -/
structure GramPositivityData {ι κ : Type*}
    [Fintype ι] [Fintype κ] where
  weight : κ → ℝ
  feature : ι → κ → ℝ
  support : Finset κ
  weight_nonneg : ∀ k ∈ support, 0 ≤ weight k

/-- Finite Riesz coordinate problem with a positive-definite Gram matrix. -/
structure RieszCoordinateData (d : ℕ) where
  gram : Matrix (Fin d) (Fin d) ℝ
  positiveDefinite : gram.PosDef
  target : Fin d → ℝ

end Secondgen.Foundations.A3
