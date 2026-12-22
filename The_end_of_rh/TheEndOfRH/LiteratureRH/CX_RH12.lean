import TheEndOfRH.LiteratureRH.Spine.CompletedFamily

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH.LiteratureRH

open LanglandsAssembly

/-! Independent receiving interface; compilation does not establish RH. -/

structure SymmetricPowerFamily where
  completed : CompletedFamily
  exponent : completed.Object → ℕ
  positive : ∀ L, 1 ≤ exponent L
  weight_eq : ∀ L, completed.weight L = (exponent L : ℝ)

def CX_RH12 (F : SymmetricPowerFamily) : Prop := F.completed.ZeroLine

/-- Backward-compatible original endpoint name. -/
abbrev RH12 := CX_RH12

#check CX_RH12

end TheEndOfRH.LiteratureRH
