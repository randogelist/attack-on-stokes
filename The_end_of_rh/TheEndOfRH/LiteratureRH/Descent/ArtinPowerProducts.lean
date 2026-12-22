import TheEndOfRH.LiteratureRH.Descent.ArtinPower
import TheEndOfRH.LiteratureRH.Descent.ArtinProviders
import TheEndOfRH.LiteratureRH.Descent.ArtinDirichletProduct

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinPowerProducts
open LanglandsAssembly

structure Certificate (a : ℂ → ℂ) where
  f : ℂ → ℂ
  meromorphic : MeromorphicOn f Set.univ
  right : ∀ s : ℂ, 1 < s.re → AnalyticAt ℂ f s ∧ f s = a s
  m : ℤ
  positive : 0 < m
  product : ArtinDirichletProduct.Data (fun s => a s ^ m)

def reduce {a : ℂ → ℂ} (P : Certificate a) : ArtinPower.Data a where
  f := P.f
  meromorphic := P.meromorphic
  right := P.right
  m := P.m
  positive := P.positive
  g := ArtinDirichletProduct.continuation P.product
  entire := ArtinDirichletProduct.entire P.product
  power := fun s hs => (ArtinDirichletProduct.agreement P.product s hs).symm

variable {A : ArtinHolomorphyData}

def provider (U : UniversalCompletedLFamily) (w : ∃ L, A.irreducibleNontrivial L)
    (p : ∀ L, A.irreducibleNontrivial L → Nonempty (Certificate (A.eulerValue L))) :
    ArtinRegularitySupply U A :=
  ArtinProviders.ofEntire U (ArtinPower.literal w
    (fun L hL => (p L hL).map reduce))

def direct (U : UniversalCompletedLFamily) (w : ∃ L, A.irreducibleNontrivial L)
    (p : ∀ L, A.irreducibleNontrivial L →
      Nonempty (ArtinDirichletProduct.Data (A.eulerValue L))) :
    ArtinRegularitySupply U A :=
  ArtinProviders.ofEntire U (ArtinDirichletProduct.literal w p)

def fromRealization {F : RHFamilyData} {B : NativeArtinMeromorphicFamily}
    (D : ProviderRH08.Realization F A B)
    (p : ∀ L, A.irreducibleNontrivial L → ∃ m : ℤ, 0 < m ∧
      Nonempty (ArtinDirichletProduct.Data (fun s => A.eulerValue L s ^ m))) :
    ArtinRegularitySupply (CanonicalProviders.root F) A := by
  apply provider _ D.witness
  intro L hL
  obtain ⟨m, hm, ⟨P⟩⟩ := p L hL
  exact ⟨⟨_, D.globalMeromorphic L hL, D.euler L hL, m, hm, P⟩⟩

#print axioms fromRealization
#print axioms provider
#print axioms direct
end TheEndOfRH.LiteratureRH.Descent.ArtinPowerProducts
