import TheEndOfRH.LiteratureRH.Descent.CX_RH08
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH08Dirichlet
open LanglandsAssembly

structure Label where
  q : ℕ
  positive : NeZero q
  χ : DirichletCharacter ℂ q

def value (D : Label) : ℂ → ℂ :=
  letI := D.positive
  DirichletCharacter.LFunction D.χ

def family : ArtinHolomorphyData where
  Object := Label
  irreducibleNontrivial := fun D => D.χ ≠ 1
  eulerValue := value
  nonzero := by
    intro D
    letI := D.positive
    refine ⟨2, by norm_num, ?_⟩
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re D.χ
      (s := 2) (.inr (by norm_num)) (by norm_num)

theorem witness : ∃ L, family.irreducibleNontrivial L := by
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  refine ⟨(⟨4, inferInstance, χ⟩ : Label), ?_⟩
  change χ ≠ 1
  have hm : χ (-1) = -1 := by
    change (Int.castRingHom ℂ) (ZMod.χ₄ (-1)) = -1
    rw [show ZMod.χ₄ (-1) = -1 by decide]
    simp
  intro he
  rw [he, MulChar.one_apply (isUnit_one.neg)] at hm
  norm_num at hm

def provider (U : UniversalCompletedLFamily) : ArtinRegularitySupply U family where
  value := value
  nontrivial := witness
  agreement := fun _ _ _ _ => rfl
  offStripRegular := by
    intro D hD s _
    letI := (D : Label).positive
    exact DirichletCharacter.differentiable_LFunction (χ := (D : Label).χ) hD s
  badPointCover := by
    intro D hD s _ hb
    letI := (D : Label).positive
    exact (hb (DirichletCharacter.differentiable_LFunction (χ := (D : Label).χ) hD s)).elim
  lineRegular := by
    intro D hD s _
    letI := (D : Label).positive
    exact DirichletCharacter.differentiable_LFunction (χ := (D : Label).χ) hD s

theorem entire : CX_RH08 family := by
  refine ⟨witness, ?_⟩
  intro D hD
  letI := (D : Label).positive
  exact ⟨value D, DirichletCharacter.differentiable_LFunction (χ := (D : Label).χ) hD,
    fun _ _ => rfl⟩

#print axioms witness
#print axioms provider
#print axioms entire
end TheEndOfRH.LiteratureRH.Descent.ProviderRH08Dirichlet
