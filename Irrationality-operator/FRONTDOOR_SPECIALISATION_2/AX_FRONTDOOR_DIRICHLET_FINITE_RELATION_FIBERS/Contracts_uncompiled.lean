import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled
import Mathlib.Data.Finsupp.Option

/-! Shared AX06 definitions. No AX03–AX05 proof candidate is imported.
The four declarations were moved verbatim from the original AX06 supplications. -/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation2

/-- The nonconstant affine combination of the deformed Dirichlet L-series. -/
noncomputable def dirichletAffineValue
    (b : ℕ) (σ : ℝ) (g : DirichletLIndex →₀ ℂ)
    (c : FrontdoorCode b σ) : ℂ :=
  g.sum (fun i z => z * dirichletLSeries b σ c i)

/-- The intermediate complex affine-fiber contract. -/
def DirichletAffineFiniteRelationFibers (b : ℕ) (σ : ℝ) : Prop :=
  ∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
    ∀ β : ℂ,
      {c : FrontdoorCode b σ | dirichletAffineValue b σ g c = β}.Finite

/-- Subtract after casting: natural truncated subtraction would be wrong. -/
def ax06SignedDigit {b : ℕ} {σ : ℝ} (c d : FrontdoorCode b σ) (n : ℕ) : ℝ :=
  (d.1 n : ℝ) - (c.1 n : ℝ)

def ax06ComplexCoefficients (K : Type*) [Field K] [Algebra K ℂ]
    (h : Option DirichletLIndex →₀ K) : DirichletLIndex →₀ ℂ :=
  Finsupp.mapRange (algebraMap K ℂ) (map_zero _) h.some

end NumberTheory.FrontdoorSpecialisation2
