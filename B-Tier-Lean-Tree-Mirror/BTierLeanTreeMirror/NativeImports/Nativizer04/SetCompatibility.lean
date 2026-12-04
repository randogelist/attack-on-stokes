import Mathlib.Order.SetNotation
import BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

/-!
# Pinned upstream versus the Init-only indexed-set core

These five equalities express the exact definitional interface that permits
the Nativizer 05 predicate core to replace the upstream indexed-set endpoint.
They are candidates for the native compiler, not verification evidence.
-/
open Set
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer04.SetCompatibility

universe u v
variable {α : Type u} {ι : Sort v}

/-- The native predicate range agrees with the canonical Mathlib range. -/
theorem range_eq (f : ι → α) :
    Nativizer05.IndexedSetCore.range f = Set.range f := rfl

/-- The native predicate union agrees with the canonical set union. -/
theorem sUnion_eq (S : Set (Set α)) :
    Nativizer05.IndexedSetCore.sUnion S = Set.sUnion S := rfl

/-- The native predicate intersection agrees with the canonical set intersection. -/
theorem sInter_eq (S : Set (Set α)) :
    Nativizer05.IndexedSetCore.sInter S = Set.sInter S := rfl

/-- The native indexed union agrees with the canonical Mathlib indexed union. -/
theorem iUnion_eq (s : ι → Set α) :
    Nativizer05.IndexedSetCore.iUnion s = Set.iUnion s := rfl

/-- The native indexed intersection agrees with the canonical Mathlib indexed intersection. -/
theorem iInter_eq (s : ι → Set α) :
    Nativizer05.IndexedSetCore.iInter s = Set.iInter s := rfl

/-- The upstream indexed-union membership proposition follows from the native core. -/
theorem mem_iUnion {x : α} {s : ι → Set α} :
    (x ∈ ⋃ i, s i) ↔ ∃ i, x ∈ s i := by
  change Nativizer05.IndexedSetCore.iUnion s x ↔ ∃ i, s i x
  exact Nativizer05.IndexedSetCore.mem_iUnion

/-- The upstream indexed-intersection membership proposition follows from the native core. -/
theorem mem_iInter {x : α} {s : ι → Set α} :
    (x ∈ ⋂ i, s i) ↔ ∀ i, x ∈ s i := by
  change Nativizer05.IndexedSetCore.iInter s x ↔ ∀ i, s i x
  exact Nativizer05.IndexedSetCore.mem_iInter

end BTierLeanTreeMirror.NativeImports.Nativizer04.SetCompatibility
