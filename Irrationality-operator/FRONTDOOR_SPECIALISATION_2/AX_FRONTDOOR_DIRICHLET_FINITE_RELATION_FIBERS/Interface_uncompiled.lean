import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.Interface_uncompiled

/-!
# AX06: FRONTDOOR finite relation fibers

This is the principal specialization theorem obligation. The output is the
exact finite-fiber proposition consumed by the countability bridge. It is
not hidden as a field of a package that assumes the same conclusion.
-/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- The nonconstant affine combination of the deformed Dirichlet L-series.
This is the analytic expression whose fibers are controlled by the
first-differing-digit argument. -/
noncomputable def dirichletAffineValue
    (b : ℕ) (σ : ℝ) (g : DirichletLIndex →₀ ℂ)
    (c : FrontdoorCode b σ) : ℂ :=
  g.sum (fun i z => z * dirichletLSeries b σ c i)

/-- Intermediate affine finite-fiber statement. The proof of AX06 is expected
to establish this for nonzero complex coefficient vectors and all targets,
then handle the constant Option-coordinate separately. -/
def DirichletAffineFiniteRelationFibers
    (b : ℕ) (σ : ℝ) : Prop :=
  ∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
    ∀ β : ℂ,
      {c : FrontdoorCode b σ | dirichletAffineValue b σ g c = β}.Finite

/-- AX06: after the leading-coefficient, absolute-summability, and
superlacunary-tail inputs, every nontrivial finite relation among the
constant 1 and the deformed L-series has a finite zero fiber. -/
def AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS
    (K : Type*) [Field K] [Algebra K ℂ] : Prop :=
  DirichletShiftLeadingCoefficient →
  AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY →
  AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE →
  ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
    DirichletFiniteRelationFibers b σ K

end NumberTheory.FrontdoorSpecialisation2
