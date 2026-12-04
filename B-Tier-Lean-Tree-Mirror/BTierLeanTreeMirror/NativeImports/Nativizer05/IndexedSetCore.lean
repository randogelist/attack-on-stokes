/-
Adapted from Mathlib at db584cd6d46c92f209a44c0f1c829460d327499d:
* Mathlib/Data/Set/Defs.lean
  Copyright (c) 2016 Microsoft Corporation. Authors: Leonardo de Moura.
* Mathlib/Data/Set/Operations.lean
  Copyright (c) 2016 Jeremy Avigad.
  Authors: Jeremy Avigad, Johannes Hölzl, Reid Barton, Kim Morrison, Patrick Massot,
  Kyle Miller, Minchao Wu, Yury Kudryashov, Floris van Doorn.
* Mathlib/Order/SetNotation.lean
  Copyright (c) 2017 Johannes Hölzl.
  Authors: Johannes Hölzl, Patrick Massot, Yury Kudryashov.

Released under Apache 2.0 as described in the accompanying LICENSE.
Changes: extract the predicate definitions and membership proofs into a
project-owned namespace, specialize the supremum/infimum layer to predicates,
and add finite certificate exhaustion. No Mathlib imports are needed here.
-/
import Init

set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

universe u v

/-- Predicate representation underlying Mathlib's `Set`. -/
abbrev Pred (α : Type u) := α → Prop

/-- Source-derived range of a function. -/
def range {ι : Sort v} {α : Type u} (f : ι → α) : Pred α :=
  fun x => ∃ y, f y = x

/-- Source-derived union of a family of predicates. -/
def sUnion {α : Type u} (S : Pred (Pred α)) : Pred α :=
  fun a => ∃ t, S t ∧ t a

/-- Source-derived intersection of a family of predicates. -/
def sInter {α : Type u} (S : Pred (Pred α)) : Pred α :=
  fun a => ∀ t, S t → t a

/-- Indexed union is union over the range. -/
def iUnion {ι : Sort v} {α : Type u} (s : ι → Pred α) : Pred α :=
  sUnion (range s)

/-- Indexed intersection is intersection over the range. -/
def iInter {ι : Sort v} {α : Type u} (s : ι → Pred α) : Pred α :=
  sInter (range s)

/-- Predicate version of Mathlib's `Set.mem_iUnion`. -/
theorem mem_iUnion {ι : Sort v} {α : Type u} {x : α}
    {s : ι → Pred α} : iUnion s x ↔ ∃ i, s i x :=
  ⟨fun ⟨_, ⟨⟨a, t_eq⟩, h⟩⟩ => ⟨a, t_eq.symm ▸ h⟩,
    fun ⟨a, h⟩ => ⟨s a, ⟨⟨a, rfl⟩, h⟩⟩⟩

/-- Predicate version of Mathlib's `Set.mem_iInter`. -/
theorem mem_iInter {ι : Sort v} {α : Type u} {x : α}
    {s : ι → Pred α} : iInter s x ↔ ∀ i, s i x :=
  ⟨fun h a => h (s a) ⟨a, rfl⟩,
    fun h _ ⟨a, eq⟩ => eq ▸ h a⟩

/-- Finite certificate budgets exhaust the image of the trace map. -/
theorem finiteTraces_exhaust {D : Type u} {W : Type v}
    (trace : W → D) (cost : W → Nat) :
    iUnion (fun k : Nat => fun a : D => ∃ x : W, trace x = a ∧ cost x ≤ k) =
      range trace := by
  apply funext
  intro a
  apply propext
  constructor
  · intro h
    cases mem_iUnion.mp h with
    | intro k hk =>
      cases hk with
      | intro x hx =>
        exact ⟨x, hx.1⟩
  · intro h
    cases h with
    | intro x hx =>
      exact mem_iUnion.mpr ⟨cost x, x, hx, Nat.le_refl _⟩

end BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore
