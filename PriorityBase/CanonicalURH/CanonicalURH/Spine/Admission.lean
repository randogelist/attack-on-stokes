import BKQRH_DUAL_HB.Spine.B12_FullURH
import URHCXReciprocal.Spine.Readout
import UniversalRH.Statement

/-! BX02 and BX03. A single genuine index must give the entire row.
The descriptor type may live above the universe of project objects. -/
set_option autoImplicit false
namespace CanonicalURH
open LanglandsAssembly TheEndOfRH URHCXSpine.Reciprocal

variable {J : Type*} (G : J → ℂ → Prop)

def admission (V : OZDI.ZeroFamily) : Prop :=
  ∃ a : V.Object → J, ∀ x z, V.zero x z ↔ G (a x) z

def oneRow (P : ℂ → Prop) : OZDI.ZeroFamily := ⟨Unit, fun _ => P⟩

theorem single_admitted (j : J) : admission G (oneRow (G j)) :=
  ⟨fun _ => j, fun _ _ => Iff.rfl⟩

theorem full_singletons :
    BKQRHDualHB.FullURH (admission G) ↔ ∀ j z, G j z → z.re = 1/2 := by
  constructor
  · intro h j z hz
    exact h (oneRow (G j)) (single_admitted G j) () z hz
  · rintro h V ⟨a, ha⟩ x z hx
    exact h (a x) z ((ha x z).mp hx)

def forget (U : UniversalCompletedLFamily) : OZDI.ZeroFamily :=
  ⟨U.Object, U.nontrivialZero⟩

theorem forget_iff (U : UniversalCompletedLFamily) :
    OZDI.URH (forget U) ↔ UNIVERSAL_RH U := Iff.rfl

theorem full_identified {U : UniversalCompletedLFamily} (e : Identification J G U) :
    BKQRHDualHB.FullURH (admission G) ↔ UNIVERSAL_RH U :=
  (full_singletons G).trans (URHCXSpine.Reciprocal.full_iff e).symm

/-- Compress an arbitrarily large registry into the actual image of its rows. -/
def imageFamily : UniversalCompletedLFamily where
  Object := Set.range G
  nontrivialZero x := x.val

def imageIdentification : Identification J G (imageFamily G) where
  realize j := (⟨G j, j, rfl⟩ : Set.range G)
  onto := by
    change ∀ x : Set.range G, ∃ j, (⟨G j, j, rfl⟩ : Set.range G) = x
    rintro ⟨_, j, rfl⟩
    exact ⟨j,rfl⟩
  exactMarks _ _ := Iff.rfl

theorem full_image :
    BKQRHDualHB.FullURH (admission G) ↔ UNIVERSAL_RH (imageFamily G) :=
  full_identified G (imageIdentification G)

def reindex (V : OZDI.ZeroFamily) {X : Type} (f : X → V.Object) : OZDI.ZeroFamily :=
  ⟨X, fun x => V.zero (f x)⟩

/-- Axioms for a rule on the zero-only interface, relative to G. -/
structure RowRule (P : OZDI.ZeroFamily → Prop) : Prop where
  singleton : ∀ j, P (oneRow (G j))
  sound : ∀ Q, P (oneRow Q) → ∃ j, ∀ z, Q z ↔ G j z
  restrict : ∀ V, P V → ∀ {X : Type} (f : X → V.Object), P (reindex V f)
  assemble : ∀ V : OZDI.ZeroFamily, (∀ x, P (oneRow (V.zero x))) → P V

theorem admission_rule : RowRule G (admission G) where
  singleton := single_admitted G
  sound := by
    rintro Q ⟨a,ha⟩
    exact ⟨a (), ha ()⟩
  restrict := by
    rintro V ⟨a,ha⟩ X f
    exact ⟨fun x => a (f x), fun x => ha (f x)⟩
  assemble := by
    intro V h
    unfold admission at h
    choose a ha using h
    exact ⟨fun x => a x (), fun x => ha x ()⟩

theorem admission_unique {P : OZDI.ZeroFamily → Prop} (r : RowRule G P) :
    P = admission G := by
  funext V
  apply propext
  constructor
  · intro h
    have row : ∀ x : V.Object, ∃ j, ∀ z, V.zero x z ↔ G j z :=
      fun x => r.sound _ (r.restrict V h (fun _ : Unit => x))
    choose a ha using row
    exact ⟨a,ha⟩
  · rintro ⟨a, ha⟩
    apply r.assemble V
    intro x
    rw [show V.zero x = G (a x) from funext (fun z => propext (ha x z))]
    exact r.singleton (a x)

#print axioms full_singletons
#print axioms full_identified
#print axioms full_image
#print axioms admission_rule
#print axioms admission_unique
end CanonicalURH
