import FDSP2_HYPERTRANSCENDENCE.main
noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2.Hyper
def oddOrdinaryLabel (χ : PrimitiveDirichletCharacter) (i : ℕ × ℕ) :
    Option Ordinary := some ⟨χ, 2 * (i.1 : ℂ) + 3, i.2⟩
theorem oddOrdinaryLabel_injective (χ : PrimitiveDirichletCharacter) :
    Function.Injective (oddOrdinaryLabel χ) := by
  intro i j h
  have he : (⟨χ, 2 * (i.1 : ℂ) + 3, i.2⟩ : Ordinary) =
      ⟨χ, 2 * (j.1 : ℂ) + 3, j.2⟩ := Option.some.inj h
  have hh := congrArg Ordinary.h he
  have hm := congrArg Ordinary.m he
  apply Prod.ext
  · have hc : (i.1 : ℂ) = (j.1 : ℂ) := by
      change 2 * (i.1 : ℂ) + 3 = 2 * (j.1 : ℂ) + 3 at hh
      linear_combination hh / 2
    exact_mod_cast hc
  · exact hm
theorem oddOrdinaryGerms_independent (χ : PrimitiveDirichletCharacter) :
    AlgebraicIndependent ℂ (baseGerm ∘ oddOrdinaryLabel χ) :=
  ordinary_with_argument.comp (oddOrdinaryLabel χ) (oddOrdinaryLabel_injective χ)
#print axioms oddOrdinaryGerms_independent
end NumberTheory.FrontdoorSpecialisation2.Hyper
