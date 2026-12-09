import LanglandsAssembly.PoissonLelongCore
import TheEndOfRH.Core.Family

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Literal all-primitive Dirichlet GRH from the existing PLSI core. -/
abbrev DIRICHLET_GRH : Prop := PoissonLelong.PrimitiveDirichletGRH

/-- Literal conductor-one and arbitrary primitive factor data. -/
structure PrimitiveDirichletFactor where
  modulus : ℕ
  nonzero : NeZero modulus
  character : DirichletCharacter ℂ modulus
  primitive : character.IsPrimitive

def PrimitiveDirichletFactor.value (D : PrimitiveDirichletFactor) : ℂ → ℂ :=
  letI : NeZero D.modulus := D.nonzero
  DirichletCharacter.LFunction D.character

end TheEndOfRH
