import TheEndOfRH.LiteratureRH.Descent.ProviderRH03
import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH04
open LanglandsAssembly CanonicalProviders ProviderRH03

def CMContinuations : Prop :=
  ∀ (k : Type) [Field k] [NumberField k], NumberField.IsCMField k →
    Nonempty (DedekindContinuation k)

theorem cm_iff (F : RHFamilyData) (hu : UNIVERSAL_RH (root F)) :
    CX_RH04 ↔ CMContinuations := by
  constructor
  · intro h k _ _ hk
    exact (h k hk).1
  · intro E k _ _ hk
    exact (field_iff F hu).2 (E k hk)

variable {K : Type} [Field K] [NumberField K]

/-- No analytic or zero-line hypothesis on any of the factors. -/
def ofCharacters {n : ℕ} (q : Fin n → ℕ) [∀ i, NeZero (q i)]
    (χ : ∀ i, DirichletCharacter ℂ (q i))
    (e : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K s =
      ∏ i, DirichletCharacter.LFunction (χ i) s) :
    DedekindContinuation K where
  value := fun s => ∏ i, DirichletCharacter.LFunction (χ i) s
  holomorphic := by
    refine DifferentiableOn.fun_finsetProd (fun i _ => ?_)
    intro s hs
    exact (DirichletCharacter.differentiableAt_LFunction (χ i) s
      (.inl (show s ≠ 1 from hs))).differentiableWithinAt
  euler_agreement := fun s hs => (e s hs).symm

theorem cm_of_factors (F : RHFamilyData) (hu : UNIVERSAL_RH (root F))
    (h : ∀ (k : Type) [Field k] [NumberField k],
      NumberField.IsCMField k → FactorsFor k) : CX_RH04 := by
  apply (cm_iff F hu).2
  intro k _ _ hk
  exact continuation_of_factors (h k hk)

#print axioms cm_iff
#print axioms ofCharacters
#print axioms cm_of_factors
end TheEndOfRH.LiteratureRH.Descent.ProviderRH04
