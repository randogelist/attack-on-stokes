import Mathlib

/-!
Signatures for the part of an inner model visible in the reduction.
All reals are shared. Higher-type membership is explicit and is never
inferred from existence in the ambient Lean universe.
-/

namespace RoyalCourtWOB

set_option autoImplicit false

abbrev Vertex := ℕ → Bool
abbrev Edge := Vertex × Vertex
abbrev Graph := Edge → Prop
abbrev Family := Set ℕ → Prop
abbrev BaseRel := Set ℕ → Set ℕ → Prop

def Cuts (c : Vertex → Prop) (e : Edge) : Prop := ¬ (c e.1 ↔ c e.2)

def ProperColor (G : Graph) (c : Vertex → Prop) : Prop :=
  ∀ e, G e → Cuts c e

structure Proper (F : Family) : Prop where
  top : F Set.univ
  bottom : ¬ F ∅
  up : ∀ {s t : Set ℕ}, F s → s ⊆ t → F t
  both : ∀ {s t : Set ℕ}, F s → F t → F (s ∩ t)

structure Ultra (U : Family) : Prop extends Proper U where
  dichotomy : ∀ s : Set ℕ, U s ∨ U sᶜ

def Free (U : Family) : Prop :=
  ∀ s : Set ℕ, U s → s.Infinite

def IsBase (B U : Family) : Prop :=
  (∀ s, B s → U s) ∧ (∀ t, U t → ∃ s, B s ∧ s ⊆ t)

/-- Non-strict ordering restricted to the base. The last field is
external well-foundedness, sufficient for an actual ground well-order. -/
structure OrdersBase (B : Family) (r : BaseRel) : Prop where
  total : ∀ s t, B s → B t → r s t ∨ r t s
  antisymm : ∀ s t, B s → B t → r s t → r t s → s = t
  trans : ∀ s t u, B s → B t → B u → r s t → r t u → r s u
  least : ∀ C : Family, (∀ s, C s → B s) → (∃ s, C s) →
    ∃ s, C s ∧ ∀ t, C t → r s t

structure House where
  family : Family → Prop
  order : Family → BaseRel → Prop
  color : (Vertex → Prop) → Prop

def UFWob (M : House) : Prop :=
  ∃ (U B : Family) (r : BaseRel), M.family U ∧ M.family B ∧ M.order B r ∧
    Ultra U ∧ Free U ∧ IsBase B U ∧ OrdersBase B r

def ExtendsFamily (F U : Family) : Prop := ∀ s, F s → U s

def BPIOmega (M : House) : Prop :=
  ∀ F : Family, M.family F → Proper F →
    ∃ U : Family, M.family U ∧ Ultra U ∧ ExtendsFamily F U

end RoyalCourtWOB
