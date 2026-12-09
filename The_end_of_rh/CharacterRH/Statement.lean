import TheEndOfRH.Endpoints.DirichletGRH.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Character-specific RH, with primitivity used in the specialization theorem. -/
def CHARACTER_RH {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ ρ : ℂ, InCriticalStrip ρ →
    DirichletCharacter.LFunction χ ρ = 0 → ρ.re = (1 : ℝ) / 2

end TheEndOfRH
