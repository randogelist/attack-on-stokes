import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.Interface_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.Interface_uncompiled

/-! Prepared AX interface; all research inputs are explicit propositions.
Native elaboration and proof verification have not been performed. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- The actual deformed combination for a nonconstant complex relation. -/
def dirichletAffineValue
    (b : ℕ) (σ : ℝ) (g : DirichletLIndex →₀ ℂ)
    (c : FrontdoorCode b σ) : ℂ :=
  g.sum (fun i z => z * dirichletLSeries b σ c i)

/-- Quantitative first-differing-digit separation, and finite affine fibers,
together with the exact Option-index fiber statement of the existing root. -/
structure DirichletRelationFiberPackage
    (b : ℕ) (σ : ℝ) (K : Type*) [Field K] [Algebra K ℂ] : Prop where
  quantitative : ∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
    ∃ N J : ℕ, 1 ≤ N ∧ relationCoefficient g N ≠ 0 ∧
      (∀ n : ℕ, n < N → relationCoefficient g n = 0) ∧
      ∀ j : ℕ, J ≤ j → ∀ c c' : FrontdoorCode b σ,
        (∀ n : ℕ, n < j → c.1 n = c'.1 n) →
        c.1 j ≠ c'.1 j →
        ‖relationCoefficient g N‖ /
          (4 * (NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
            (N : ℝ) ^ (2 * (j + 1))) ≤
          ‖dirichletAffineValue b σ g c' -
            dirichletAffineValue b σ g c‖
  affine_finite : ∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
    ∀ β : ℂ, {c : FrontdoorCode b σ |
      dirichletAffineValue b σ g c = β}.Finite
  endpoint_finite : DirichletFiniteRelationFibers b σ K

/-- AX06 consumes the leading-coefficient, summability, and tail interfaces.
The constant-only relation is included in endpoint_finite. -/
def AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS
    (K : Type*) [Field K] [Algebra K ℂ] : Prop :=
  DirichletShiftLeadingCoefficient →
  AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY →
  AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE →
  ∀ b σ, 2 ≤ b → 0 < σ → σ < 1 →
    DirichletRelationFiberPackage b σ K

end NumberTheory.FrontdoorSpecialisation2
