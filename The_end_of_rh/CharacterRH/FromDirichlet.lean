import TheEndOfRH.Providers.Coverage

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

open scoped BigOperators

theorem DIRICHLET_TO_CHARACTER (h : DIRICHLET_GRH)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    CHARACTER_RH χ := by
  intro ρ hs hz
  exact h q χ hp ρ hs.1 hs.2 hz

end TheEndOfRH
