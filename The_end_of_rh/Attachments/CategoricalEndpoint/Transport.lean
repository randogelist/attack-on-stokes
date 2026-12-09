import TheEndOfRH.Endpoints.CategoricalEndpoint.Statement
import TheEndOfRH.Core.Family

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Morphisms of marked spectral sets preserve the actual complex zero.
They need not preserve object labels or be injective. -/
structure SpectralHom (U V : UniversalCompletedLFamily) where
  toFun : SpectralObject U → SpectralObject V
  preserves_zero : ∀ p, (toFun p).val.2 = p.val.2

def SpectralHom.id (U : UniversalCompletedLFamily) : SpectralHom U U where
  toFun := fun p => p
  preserves_zero := fun _ => rfl

def SpectralHom.comp {U V W : UniversalCompletedLFamily}
    (f : SpectralHom U V) (g : SpectralHom V W) : SpectralHom U W where
  toFun := fun p => g.toFun (f.toFun p)
  preserves_zero := fun p =>
    (g.preserves_zero (f.toFun p)).trans (f.preserves_zero p)

theorem SpectralHom.extensional
    {U V : UniversalCompletedLFamily} {f g : SpectralHom U V}
    (h : ∀ p, f.toFun p = g.toFun p) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have he : f = g := funext h
      cases he
      rfl

theorem SpectralHom.id_comp {U V : UniversalCompletedLFamily}
    (f : SpectralHom U V) :
    (SpectralHom.id U).comp f = f := by
  apply SpectralHom.extensional
  intro p
  rfl

theorem SpectralHom.comp_id {U V : UniversalCompletedLFamily}
    (f : SpectralHom U V) :
    f.comp (SpectralHom.id V) = f := by
  apply SpectralHom.extensional
  intro p
  rfl

theorem SpectralHom.comp_assoc {U V W X : UniversalCompletedLFamily}
    (f : SpectralHom U V) (g : SpectralHom V W) (h : SpectralHom W X) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  apply SpectralHom.extensional
  intro p
  rfl

/-- Restrict a spectral morphism to the real locus. -/
def SpectralHom.realMap {U V : UniversalCompletedLFamily}
    (f : SpectralHom U V) : RealLocus U → RealLocus V :=
  fun p => ⟨f.toFun p.val,
    (congrArg Complex.re (f.preserves_zero p.val)).trans p.property⟩

/-- Naturality square for the counit, on underlying spectral sets. -/
theorem SpectralHom.realLocus_natural
    {U V : UniversalCompletedLFamily} (f : SpectralHom U V) :
    realLocusCounit V ∘ f.realMap = f.toFun ∘ realLocusCounit U := by
  rfl

theorem SpectralHom.realMap_id (U : UniversalCompletedLFamily) :
    (SpectralHom.id U).realMap = fun p => p := by
  funext p
  apply Subtype.ext
  rfl

theorem SpectralHom.realMap_comp
    {U V W : UniversalCompletedLFamily}
    (f : SpectralHom U V) (g : SpectralHom V W) :
    (f.comp g).realMap = g.realMap ∘ f.realMap := by
  funext p
  apply Subtype.ext
  rfl

/-- A map into the real-locus object, still preserving the complex zero. -/
structure RealLocusHom (X U : UniversalCompletedLFamily) where
  toFun : SpectralObject X → RealLocus U
  preserves_zero : ∀ p, (toFun p).val.val.2 = p.val.2

theorem RealLocusHom.extensional
    {X U : UniversalCompletedLFamily} {f g : RealLocusHom X U}
    (h : ∀ p, f.toFun p = g.toFun p) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have he : f = g := funext h
      cases he
      rfl

/-- Every spectral map from an already line-supported source factors
through the real-locus counit. The target U is arbitrary. -/
def SpectralHom.factorThroughReal
    {X U : UniversalCompletedLFamily} (hX : UNIVERSAL_RH X)
    (f : SpectralHom X U) : RealLocusHom X U where
  toFun := fun p => ⟨f.toFun p,
    (congrArg Complex.re (f.preserves_zero p)).trans
      (hX p.val.1 p.val.2 p.property)⟩
  preserves_zero := f.preserves_zero

def RealLocusHom.forget {X U : UniversalCompletedLFamily}
    (f : RealLocusHom X U) : SpectralHom X U where
  toFun := fun p => (f.toFun p).val
  preserves_zero := f.preserves_zero

/-- Hom-set universal property of the real-locus coreflection.
The proof uses only the source's line support. It makes no RH assertion
about U and has no converse implication between RH families.
This is the set-level adjunction harness, with explicit identities,
composition and naturality; no CategoryTheory instance is required. -/
def realLocusHomEquiv (X U : UniversalCompletedLFamily)
    (hX : UNIVERSAL_RH X) : SpectralHom X U ≃ RealLocusHom X U where
  toFun := SpectralHom.factorThroughReal hX
  invFun := RealLocusHom.forget
  left_inv := by
    intro f
    apply SpectralHom.extensional
    intro p
    rfl
  right_inv := by
    intro f
    apply RealLocusHom.extensional
    intro p
    apply Subtype.ext
    rfl

/-- Exact coverage gives a coordinate-preserving spectral morphism.
The choice is made over the given coverage proofs, not over RH proofs. -/
def spectralHomOfZeroCover {U V : UniversalCompletedLFamily}
    (C : ZeroCover U V) : SpectralHom U V where
  toFun := fun p =>
    ⟨(Classical.choose (C p.val.1 p.val.2 p.property), p.val.2),
      Classical.choose_spec (C p.val.1 p.val.2 p.property)⟩
  preserves_zero := fun _ => rfl

/-- Downward RH transport along an actual spectral morphism. -/
theorem SPECTRAL_HOM_DOWNWARD_RH
    {U V : UniversalCompletedLFamily}
    (f : SpectralHom U V) (h : UNIVERSAL_RH V) : UNIVERSAL_RH U := by
  intro L ρ hz
  let p : SpectralObject U := ⟨(L, ρ), hz⟩
  have he := h (f.toFun p).val.1 (f.toFun p).val.2 (f.toFun p).property
  exact (congrArg Complex.re (f.preserves_zero p)).symm.trans he

/-- The categorical endpoint inherits the explicit inverse of the
counit, using only the already derived downward Universal RH law. -/
def realLocusEquivOfUniversal (U : UniversalCompletedLFamily)
    (h : UNIVERSAL_RH U) : RealLocus U ≃ SpectralObject U where
  toFun := realLocusCounit U
  invFun := fun p => ⟨p, h p.val.1 p.val.2 p.property⟩
  left_inv := by
    intro p
    apply Subtype.ext
    rfl
  right_inv := fun _ => rfl

end TheEndOfRH
