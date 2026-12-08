import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.Interface_uncompiled

/-!
# AX06: FRONTDOOR finite relation fibers

This is the principal specialization theorem obligation. It is stated
directly as a finite-fiber conclusion, rather than as a package containing
the conclusion as one of its own fields.
-/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- The nonconstant affine combination of the deformed Dirichlet L-series. -/
noncomputable def dirichletAffineValue
    (b : ℕ) (σ : ℝ) (g : DirichletLIndex →₀ ℂ)
    (c : FrontdoorCode b σ) : ℂ :=
  g.sum (fun i z => z * dirichletLSeries b σ c i)

/-- The finite-fiber property for every nonzero finite complex coefficient
vector and every affine target. This is the analytic conclusion AX06 must
derive from the leading-coefficient and FRONTDOOR tail estimates. -/
def DirichletAffineFiniteRelationFibers
    (b : ℕ) (σ : ℝ) : Prop :=
  ∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
    ∀ β : ℂ,
      {c : FrontdoorCode b σ | dirichletAffineValue b σ g c = β}.Finite

/-- AX06 is the finite-fiber theorem, parameterized by its earlier structural
inputs. The Option-indexed endpoint fibers are derived in the countability
bridge, not assumed as a field of this package. -/
def AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS
    (K : Type*) [Field K] [Algebra K ℂ] : Prop :=
  DirichletShiftLeadingCoefficient →
  AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY →
  AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE →
  ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
    DirichletAffineFiniteRelationFibers b σ

end NumberTheory.FrontdoorSpecialisation2
