import TheEndOfRH.LiteratureRH.Descent.ArtinIntrinsic
import TheEndOfRH.LiteratureRH.Descent.ArtinProviders

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinNativePair
open CanonicalProviders ProviderRH07Euler ArtinIntrinsic

variable {F : RHFamilyData} {A : ArtinHolomorphyData} {B : NativeArtinMeromorphicFamily}

structure Data (H : StripLFamily) (A : ArtinHolomorphyData)
    (B : NativeArtinMeromorphicFamily) where
  E : Euler H B
  witness : ∃ L, A.irreducibleNontrivial L
  index : A.Object → B.Object
  right : ∀ L, A.irreducibleNontrivial L → ∀ s : ℂ, 1 < s.re →
    AnalyticAt ℂ (B.value (index L)) s ∧ B.value (index L) s = A.eulerValue L s
  exterior : ∀ L, A.irreducibleNontrivial L → ∀ s : ℂ, ¬ InCriticalStrip s →
    0 ≤ meromorphicOrderAt (B.value (index L)) s
  grouped : ∀ L, A.irreducibleNontrivial L → ArtinCancellation.Grouped H E (index L)

def realize (F : RHFamilyData) (P : Data F.finiteHecke A B) :
    ProviderRH08.Realization { F with artin := orders B } A B where
  witness := P.witness
  index := P.index
  readout := ArtinIntrinsic.readout (factorization P.E)
  globalMeromorphic := fun L _ => P.E.artin (P.index L)
  euler := P.right
  exterior := P.exterior

theorem entire (F : RHFamilyData) (P : Data F.finiteHecke A B) : CX_RH08 A :=
  ArtinCancellation.entire (realize F P) P.E P.grouped

def providers (F : RHFamilyData) (P : Data F.finiteHecke A B)
    (eq : F.artin = orders B) :
    BrauerOrderSupply F.finiteHecke F.artin × ArtinRegularitySupply (root F) A := by
  refine ⟨?_, ArtinProviders.ofEntire (root F) (entire F P)⟩
  rw [eq]
  exact supply P.E

theorem endpoints (F : RHFamilyData) (P : Data F.finiteHecke A B)
    (eq : F.artin = orders B) (hu : UNIVERSAL_RH (root F)) :
    CX_RH07 F.artin ∧ CX_RH08 A := by
  obtain ⟨L, _⟩ := P.witness
  exact ⟨matched F P.E eq ⟨P.index L⟩ hu, entire F P⟩

#print axioms entire
#print axioms providers
#print axioms endpoints
end TheEndOfRH.LiteratureRH.Descent.ArtinNativePair
