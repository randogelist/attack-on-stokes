import Mathlib
set_option autoImplicit false

namespace PoissonLelong

/-- The literal primitive Dirichlet GRH proposition in the open critical strip. -/
def PrimitiveDirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      DirichletCharacter.LFunction χ ρ = 0 → ρ.re = (1 : ℝ) / 2

end PoissonLelong
