import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

end Secondgen.Foundations.A3
