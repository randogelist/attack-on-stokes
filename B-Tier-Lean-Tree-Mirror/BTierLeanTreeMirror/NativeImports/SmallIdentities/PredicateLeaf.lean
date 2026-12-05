/-
Predicate extensionality/range declaration slice.
Adapted from Mathlib/Data/Set/Defs.lean and Mathlib/Data/Set/Operations.lean.
Copyright (c) 2016 Microsoft Corporation and Jeremy Avigad.
Released under Apache 2.0. Upstream: db584cd6d46c92f209a44c0f1c829460d327499d.
Reuse the existing Init-only IndexedSetCore; do not clone its range or intersection.
-/
import BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.SmallIdentities.PredicateLeaf

open BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

universe u v w
variable {D : Type u} {X : Sort v}

theorem ext {A B : Pred D} (h : ∀ a : D, A a ↔ B a) : A = B :=
  funext (fun a => propext (h a))

theorem mem_range (f : X → D) (a : D) :
    range f a ↔ ∃ x, f x = a :=
  Iff.rfl

/-- Receiver for StrongMeasureman.Windows.range_read. -/
theorem range_eq_of_iff {Y : Sort w} (f : X → D) (g : Y → D)
    (h : ∀ a : D, (∃ x, f x = a) ↔ ∃ y, g y = a) :
    range f = range g :=
  ext h

/-- Receiver for StrongMeasureman.Windows.range_global_eq_iInter_cofinal. -/
theorem range_eq_iInter_of_iff {I : Sort w} (f : X → D) (A : I → Pred D)
    (h : ∀ a : D, (∃ x, f x = a) ↔ ∀ i, A i a) :
    range f = iInter A := by
  apply ext
  intro a
  exact (h a).trans (mem_iInter (s := A) (x := a)).symm

end BTierLeanTreeMirror.NativeImports.SmallIdentities.PredicateLeaf
