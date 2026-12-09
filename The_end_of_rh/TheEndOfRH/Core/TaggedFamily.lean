import TheEndOfRH.Core.Family

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Small tagged union of already specified marked families.
The family is constructed before any Master or RH hypothesis. -/
def taggedFamily {I : Type} (V : I → UniversalCompletedLFamily) :
    UniversalCompletedLFamily where
  Object := Σ i : I, (V i).Object
  nontrivialZero := fun L ρ => (V L.1).nontrivialZero L.2 ρ

/-- The actual injection of each family into the tagged family. -/
def taggedFamilyInclusion {I : Type} (V : I → UniversalCompletedLFamily)
    (i : I) (L : (V i).Object) : (taggedFamily V).Object :=
  ⟨i, L⟩

theorem taggedFamilyInclusion_injective {I : Type}
    (V : I → UniversalCompletedLFamily) (i : I) :
    Function.Injective (taggedFamilyInclusion V i) := by
  intro L M h
  change (Sigma.mk i L : Sigma fun j => (V j).Object) = Sigma.mk i M at h
  cases h
  rfl

theorem taggedFamilyInclusion_zero {I : Type}
    (V : I → UniversalCompletedLFamily) (i : I)
    (L : (V i).Object) (ρ : ℂ)
    (hz : (V i).nontrivialZero L ρ) :
    (taggedFamily V).nontrivialZero (taggedFamilyInclusion V i L) ρ :=
  hz

theorem taggedFamily_cover {I : Type}
    (V : I → UniversalCompletedLFamily) (i : I) :
    ZeroCover (V i) (taggedFamily V) := by
  intro L ρ hz
  exact ⟨taggedFamilyInclusion V i L, taggedFamilyInclusion_zero V i L ρ hz⟩

/-- Descend from the fixed tagged Universal family to any indexed branch. -/
theorem TAGGED_UNIVERSAL_TO_BRANCH {I : Type}
    (V : I → UniversalCompletedLFamily) (i : I)
    (h : UNIVERSAL_RH_PLUS (taggedFamily V)) :
    UNIVERSAL_RH_PLUS (V i) :=
  restrictRH (taggedFamily_cover V i) h

/-- Coverage of each component in a common family gives coverage of the
tagged family there. This is a structural cover theorem, not an upward
implication between conjectures. -/
theorem taggedFamily_cover_of_components {I : Type}
    (V : I → UniversalCompletedLFamily) (W : UniversalCompletedLFamily)
    (C : ∀ i, ZeroCover (V i) W) :
    ZeroCover (taggedFamily V) W := by
  intro L ρ hz
  exact C L.1 L.2 ρ hz

end TheEndOfRH
