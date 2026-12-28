import RoyalCourtContinuum.Spine.Color

/-! The quotient is built from colorings. A comparison reads only the
coordinates given by one function. -/
set_option autoImplicit false
namespace RoyalCourtContinuum
noncomputable section
universe u
variable {α : Type u}

/-- The target reads a subset by pulling it back to the source. -/
def ColorPull (source : Color α) (f : α → α) (target : Color α) : Prop :=
  ∀ A : Set α, target.bit A ↔ source.bit (f ⁻¹' A)

def Reduces (target source : Color α) : Prop := ∃ f, ColorPull source f target

theorem Reduces.refl (c : Color α) : Reduces c c := ⟨id,fun _ => Iff.rfl⟩

theorem Reduces.trans {a b c : Color α} (h : Reduces a b) (k : Reduces b c) :
    Reduces a c := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨f ∘ g,fun A => (hf A).trans (hg (f ⁻¹' A))⟩

def colorSetoid (α : Type u) : Setoid (Color α) where
  r c d := Reduces c d ∧ Reduces d c
  iseqv := by
    constructor
    · exact fun c => ⟨Reduces.refl c,Reduces.refl c⟩
    · intro a b h
      exact ⟨h.2,h.1⟩
    · intro a b c h k
      exact ⟨Reduces.trans h.1 k.1,Reduces.trans k.2 h.2⟩

def Court (α : Type u) := Quotient (colorSetoid α)

def colorClass (c : Color α) : Court α := Quotient.mk (colorSetoid α) c

theorem has_color (x : Court α) : ∃ c : Color α, colorClass c = x :=
  Quotient.exists_rep (s := colorSetoid α) x

def courtLE (x y : Court α) : Prop :=
  Quotient.liftOn₂ (show Quotient (colorSetoid α) from x)
    (show Quotient (colorSetoid α) from y) Reduces (by
    intro a b a' b' h k
    exact propext ⟨fun t => Reduces.trans h.2 (Reduces.trans t k.1),
      fun t => Reduces.trans h.1 (Reduces.trans t k.2)⟩)

instance : PartialOrder (Court α) where
  le := courtLE
  le_refl := by
    intro x
    obtain ⟨c,rfl⟩ := has_color x
    exact Reduces.refl c
  le_trans := by
    intro x y z
    obtain ⟨a,rfl⟩ := has_color x
    obtain ⟨b,rfl⟩ := has_color y
    obtain ⟨c,rfl⟩ := has_color z
    intro h k
    exact Reduces.trans (a := a) (b := b) (c := c) h k
  le_antisymm := by
    intro x y
    obtain ⟨a,rfl⟩ := has_color x
    obtain ⟨b,rfl⟩ := has_color y
    intro h k
    exact Quotient.sound (s := colorSetoid α) (a := a) (b := b) ⟨h,k⟩

theorem colorClass_le {a b : Color α} : colorClass a ≤ colorClass b ↔ Reduces a b :=
  Iff.rfl

def cls (U : Ultrafilter α) : Court α := colorClass (readout U)

theorem cls_point (c : Color α) : cls c.point = colorClass c := by
  unfold cls
  rw [readout_point]

theorem has_rep (x : Court α) : ∃ U : Ultrafilter α, cls U = x := by
  obtain ⟨c,rfl⟩ := has_color x
  exact ⟨c.point, cls_point c⟩

def rep (x : Court α) : Ultrafilter α := Classical.choose (has_rep x)

@[simp] theorem cls_rep (x : Court α) : cls (rep x) = x :=
  Classical.choose_spec (has_rep x)

/-- A comparison of classes is exactly Rudin–Keisler reduction of representatives. -/
theorem cls_le {U V : Ultrafilter α} : cls U ≤ cls V ↔ ∃ f : α → α, V.map f = U := by
  change Reduces (readout U) (readout V) ↔ _
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f,Ultrafilter.ext fun A => (hf A).symm⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f,fun _ => Iff.rfl⟩

theorem rep_le {x y : Court α} : x ≤ y ↔ ∃ f : α → α, (rep y).map f = rep x := by
  rw [← cls_le, cls_rep, cls_rep]

end
end RoyalCourtContinuum
