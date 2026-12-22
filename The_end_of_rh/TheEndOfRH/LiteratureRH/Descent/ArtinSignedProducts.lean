import TheEndOfRH.LiteratureRH.Descent.ArtinIntrinsic
import TheEndOfRH.LiteratureRH.Descent.ProviderRH10

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinSignedProducts
open LanglandsAssembly CanonicalProviders ArtinIntrinsic

structure Word (H : StripLFamily) where
  count : ℕ
  factor : Fin count → H.Object
  exponent : Fin count → ℤ

def products (H : StripLFamily) : NativeArtinMeromorphicFamily where
  Object := Word H
  value := fun w => ∏ i : Fin w.count, (H.value (w.factor i)) ^ (w.exponent i)
  meromorphic := by
    intro w s hs
    exact MeromorphicAt.prod (fun i _ =>
      (ProviderRH07.analytic H (w.factor i) s hs).meromorphicAt.zpow (w.exponent i))

def germs (H : StripLFamily) : BrauerGermFactorization H (products H) where
  count := fun w => (w : Word H).count
  factors := fun w => (w : Word H).factor
  exponent := fun w => (w : Word H).exponent
  local_factorization := fun _ _ _ => Filter.EventuallyEq.rfl

def provider (H : StripLFamily) : BrauerOrderSupply H (orders (products H)) :=
  ProviderRH07.brauer (germs H) (readout (germs H))

theorem lift {U : UniversalCompletedLFamily} {H : StripLFamily}
    (C : StripCover U H) (hu : UNIVERSAL_RH U) :
    NATIVE_ARTIN_RH (products H) ∧ CX_RH07 (orders (products H)) := by
  obtain ⟨L⟩ := C.inhabited
  let w : Word H := ⟨1, fun _ => L, fun _ => 1⟩
  exact ⟨FINITE_HECKE_TO_NATIVE_ARTIN H _ (germs H) (URH_to_CX_RH06 C hu).2,
    URH_to_CX_RH07 C (provider H) ⟨w⟩ hu⟩

theorem dirichletProducts (F : RHFamilyData) (hu : UNIVERSAL_RH (root F)) :
    NATIVE_ARTIN_RH (products ProviderRH10.family) ∧
    CX_RH07 (orders (products ProviderRH10.family)) :=
  lift (ProviderRH10.provider F) hu

#print axioms provider
#print axioms dirichletProducts
end TheEndOfRH.LiteratureRH.Descent.ArtinSignedProducts
