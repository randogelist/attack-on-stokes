import TheEndOfRH.LiteratureRH.Descent.ArtinCancellation

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.ArtinProviders
open LanglandsAssembly CanonicalProviders ProviderRH08 ProviderRH07Euler

variable {A : ArtinHolomorphyData} {F : RHFamilyData} {B : NativeArtinMeromorphicFamily}

def ofEntire (U : UniversalCompletedLFamily) (h : CX_RH08 A) :
    ArtinRegularitySupply U A := by
  classical
  let f : A.Object → ℂ → ℂ := fun L =>
    if hL : A.irreducibleNontrivial L then Classical.choose (h.2 L hL) else A.eulerValue L
  have spec (L : A.Object) (hL : A.irreducibleNontrivial L) :
      Differentiable ℂ (f L) ∧ ∀ s : ℂ, 1 < s.re → f L s = A.eulerValue L s := by
    dsimp only [f]
    rw [dif_pos hL]
    exact Classical.choose_spec (h.2 L hL)
  exact {
    value := f
    nontrivial := h.1
    agreement := fun L hL => (spec L hL).2
    offStripRegular := fun L hL s _ => (spec L hL).1 s
    badPointCover := fun L hL s _ hb => (hb ((spec L hL).1 s)).elim
    lineRegular := fun L hL s _ => (spec L hL).1 s }

theorem provider_iff {U : UniversalCompletedLFamily} (hu : UNIVERSAL_RH U) :
    Nonempty (ArtinRegularitySupply U A) ↔ CX_RH08 A := by
  constructor
  · rintro ⟨p⟩
    exact URH_to_CX_RH08 p hu
  · exact fun h => ⟨ofEntire U h⟩

def paired (D : Realization F A B) (E : Euler F.finiteHecke B)
    (h : ArtinCancellation.Effective D E) :
    BrauerOrderSupply F.finiteHecke F.artin × ArtinRegularitySupply (root F) A :=
  ⟨ProviderRH07.brauer (factorization E) D.readout,
    ofEntire (root F) (ArtinCancellation.entire D E h)⟩

theorem endpoints (D : Realization F A B) (E : Euler F.finiteHecke B)
    (h : ArtinCancellation.Effective D E) :
    CX_RH08 A ∧ (UNIVERSAL_RH (root F) → CX_RH07 F.artin) := by
  refine ⟨ArtinCancellation.entire D E h, ?_⟩
  obtain ⟨L, _⟩ := D.witness
  exact signed F E D.readout ⟨D.index L⟩

#print axioms ofEntire
#print axioms paired
#print axioms endpoints
end TheEndOfRH.LiteratureRH.Descent.ArtinProviders
