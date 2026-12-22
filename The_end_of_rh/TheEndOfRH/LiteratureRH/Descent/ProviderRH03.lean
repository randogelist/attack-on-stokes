import TheEndOfRH.LiteratureRH.Descent.CanonicalProviders
import FiniteHeckeGRH.FromDedekind

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ProviderRH03
open CanonicalProviders

variable {K : Type} [Field K] [NumberField K]

/-- Every supplied continuation already has the strip law under canonical URH. -/
theorem field_iff (F : RHFamilyData) (hu : UNIVERSAL_RH (root F)) :
    DedekindFieldRH K ↔ Nonempty (DedekindContinuation K) := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro f s hs hz
  obtain ⟨M, hM⟩ := dedekindZero F K f s hs hz
  exact hu M s hM

def RealContinuations : Prop :=
  ∀ (k : Type) [Field k] [NumberField k], NumberField.IsTotallyReal k →
    Nonempty (DedekindContinuation k)

theorem real_iff (F : RHFamilyData) (hu : UNIVERSAL_RH (root F)) :
    CX_RH03 ↔ RealContinuations := by
  constructor
  · intro h k _ _ hk
    exact (h k hk).1
  · intro E k _ _ hk
    exact (field_iff F hu).2 (E k hk)

/-- Only factors actually used in this field need punctured holomorphy. -/
def ofFactors {H : StripLFamily} {L : H.Object}
    (P : HeckeEulerFactorization H L K)
    (hol : ∀ i, DifferentiableOn ℂ (H.value (P.factors i)) ({1}ᶜ : Set ℂ)) :
    DedekindContinuation K where
  value := fun s => ∏ i : Fin P.count, H.value (P.factors i) s
  holomorphic := DifferentiableOn.fun_finsetProd (fun i _ => hol i)
  euler_agreement := fun s hs => (P.euler_identity s hs).symm

def FactorsFor (k : Type) [Field k] [NumberField k] : Prop :=
  ∃ (H : StripLFamily) (L : H.Object) (P : HeckeEulerFactorization H L k),
    ∀ i, DifferentiableOn ℂ (H.value (P.factors i)) ({1}ᶜ : Set ℂ)

theorem continuation_of_factors (h : FactorsFor K) :
    Nonempty (DedekindContinuation K) := by
  obtain ⟨H, L, P, hol⟩ := h
  exact ⟨ofFactors P hol⟩

theorem real_of_factors (F : RHFamilyData) (hu : UNIVERSAL_RH (root F))
    (h : ∀ (k : Type) [Field k] [NumberField k],
      NumberField.IsTotallyReal k → FactorsFor k) : CX_RH03 := by
  apply (real_iff F hu).2
  intro k _ _ hk
  exact continuation_of_factors (h k hk)

#print axioms field_iff
#print axioms real_iff
#print axioms real_of_factors
end TheEndOfRH.LiteratureRH.Descent.ProviderRH03
