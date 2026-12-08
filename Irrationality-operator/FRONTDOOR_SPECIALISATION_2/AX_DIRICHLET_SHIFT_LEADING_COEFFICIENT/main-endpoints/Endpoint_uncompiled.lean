import FRONTDOOR_SPECIALISATION_2.AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION.«main-endpoints».Endpoint_uncompiled

/-! Prepared AX interface; all research inputs are explicit propositions.
Native elaboration and proof verification have not been performed. -/

noncomputable section

open scoped BigOperators

namespace NumberTheory.FrontdoorSpecialisation2

/-- The absolutely convergent real zeta(3) majorant. -/
def dirichletLBound : ℝ :=
  ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) ^ 3)

/-- Dirichlet coefficients of a finitely supported complex relation. -/
def relationCoefficient (g : DirichletLIndex →₀ ℂ) (n : ℕ) : ℂ :=
  g.sum (fun i z => z * dirichletCoefficient i n)

/-- A finite combination of the actual shifted L-values. -/
def relationShift (g : DirichletLIndex →₀ ℂ) (r : ℕ) : ℂ :=
  g.sum (fun i z => z * dirichletLValue i r)

def relationBound (g : DirichletLIndex →₀ ℂ) : ℝ :=
  dirichletLBound * g.sum (fun _ z => ‖z‖)

/-- The least nonzero coefficient, uniform remainder bound, and eventual
lower bound. The shift index agrees with the existing endpoint. -/
def DirichletShiftLeadingCoefficient : Prop :=
  ∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
    ∃ N : ℕ, 1 ≤ N ∧
      relationCoefficient g N ≠ 0 ∧
      (∀ n : ℕ, n < N → relationCoefficient g n = 0) ∧
      (∀ r : ℕ,
        ‖(N : ℂ) ^ (2 * r) * relationShift g r -
          relationCoefficient g N‖ ≤
          relationBound g *
            ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ (2 * r)) ∧
      (∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        ‖relationCoefficient g N‖ / (2 * (N : ℝ) ^ (2 * r)) ≤
          ‖relationShift g r‖)

/-- AX03 is a bridge, not an assumed independence conclusion. -/
def AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT : Prop :=
  LinearIndependent ℂ dirichletCoefficient →
  (∀ i, dirichletCoefficient i 0 = 0) →
  DirichletShiftLeadingCoefficient

end NumberTheory.FrontdoorSpecialisation2
