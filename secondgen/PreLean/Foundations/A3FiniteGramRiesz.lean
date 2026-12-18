import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A3 — Finite Gram and Riesz coordinate interface

The Gram kernel and its quadratic form are represented explicitly.
Positive definiteness and the inverse-matrix Riesz reconstruction are
the next theorem layer; linear independence is an essential hypothesis.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A3

/-- Finite weighted Gram matrix of a feature family. -/
def gramMatrix {ι κ : Type*} [Fintype κ]
    (w : κ → ℝ) (v : ι → κ → ℝ) (s : Finset κ) :
    Matrix ι ι ℝ :=
  fun i j => ∑ k ∈ s, w k * v i k * v j k

/-- Sum-of-squares feature quadratic associated with the Gram matrix. -/
def featureQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ℝ) (v : ι → κ → ℝ) (s : Finset κ)
    (c : ι → ℝ) : ℝ :=
  ∑ k ∈ s, w k * (∑ i, c i * v i k) ^ 2

/-- Matrix quadratic form of the Gram matrix. -/
def gramQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : κ → ℝ) (v : ι → κ → ℝ) (s : Finset κ)
    (c : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * (gramMatrix w v s i j) * c j

/-- The nonnegativity theorem is to be discharged from the feature
quadratic identity and nonnegative weights. -/
structure GramPositivityData {ι κ : Type*}
    [Fintype ι] [Fintype κ] where
  weight : κ → ℝ
  feature : ι → κ → ℝ
  support : Finset κ
  weight_nonneg : ∀ k ∈ support, 0 ≤ weight k

/-- Coordinate form of the finite Riesz problem. The invertibility proof
is supplied by strict positive definiteness of the Gram matrix. -/
structure RieszCoordinateData (d : ℕ) where
  gram : Matrix (Fin d) (Fin d) ℝ
  positiveDefinite : gram.PosDef
  target : Fin d → ℝ

end Secondgen.Foundations.A3
