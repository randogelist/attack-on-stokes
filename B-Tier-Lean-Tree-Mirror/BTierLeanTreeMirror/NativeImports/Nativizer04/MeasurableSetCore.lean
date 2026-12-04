/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the accompanying LICENSE.
Authors: Johannes Hölzl, Mario Carneiro

Modified for attack-on-stokes, Nativizer 04, batch N04.6.
Pinned Mathlib revision: db584cd6d46c92f209a44c0f1c829460d327499d.
Source: Mathlib/MeasureTheory/MeasurableSpace/Defs.lean.
The original measurability proof chain is reproduced using the canonical
sigma-algebra fields, with a direct Nat-indexed union and intersection
specialization and a namespaced countable-union proof for subtype indices.
The canonical MeasurableSpace, MeasurableSet and Set definitions are retained.
No native compiler result is asserted.
-/
import Mathlib.MeasureTheory.MeasurableSpace.Defs

open Set Encodable Function Equiv

set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer04.MeasurableSetCore

universe u v
variable {α : Type u} [m : MeasurableSpace α] {s t : Set α}

/-- Pinned empty-set law, using the defining sigma-algebra field. -/
theorem empty : MeasurableSet (∅ : Set α) :=
  MeasurableSpace.measurableSet_empty m

/-- Pinned complement law, using the defining sigma-algebra field. -/
theorem compl (hs : MeasurableSet s) : MeasurableSet sᶜ :=
  MeasurableSpace.measurableSet_compl m s hs

/-- Pinned complement reversal through the local complement proof. -/
theorem of_compl (hs : MeasurableSet sᶜ) : MeasurableSet s :=
  compl_compl s ▸ MeasurableSetCore.compl hs

/-- Natural-number specialization of the pinned countable union theorem. -/
theorem iUnion_nat {f : Nat → Set α} (h : ∀ i, MeasurableSet (f i)) :
    MeasurableSet (⋃ i, f i) :=
  m.measurableSet_iUnion f h

/-- Pinned countable union proof, reduced to the local Nat union law. -/
theorem iUnion_countable {ι : Sort v} [Countable ι] {f : ι → Set α}
    (h : ∀ i, MeasurableSet (f i)) : MeasurableSet (⋃ i, f i) := by
  cases isEmpty_or_nonempty ι with
  | inl hEmpty =>
    letI := hEmpty
    rw [Set.iUnion_of_empty]
    exact MeasurableSetCore.empty
  | inr hNonempty =>
    letI := hNonempty
    rcases exists_surjective_nat ι with ⟨e, he⟩
    rw [← iUnion_congr_of_surjective _ he (fun _ => rfl)]
    exact MeasurableSetCore.iUnion_nat fun i => h (e i)

/-- Pinned intersection proof, specialized to natural-number windows. -/
theorem iInter_nat {f : Nat → Set α} (h : ∀ i, MeasurableSet (f i)) :
    MeasurableSet (⋂ i, f i) :=
  MeasurableSetCore.of_compl <| by
    rw [Set.compl_iInter]
    exact MeasurableSetCore.iUnion_nat fun i => MeasurableSetCore.compl (h i)

/-- Pinned binary union proof, through the local countable-union law. -/
theorem union (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ∪ t) := by
  rw [union_eq_iUnion]
  exact MeasurableSetCore.iUnion_countable (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- Pinned binary intersection proof, using the local complement/union laws. -/
theorem inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ t) := by
  rw [inter_eq_compl_compl_union_compl]
  exact MeasurableSetCore.compl
    (MeasurableSetCore.union (MeasurableSetCore.compl hs) (MeasurableSetCore.compl ht))

/-- Pinned set difference proof, using the local intersection/complement laws. -/
theorem diff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s \ t) :=
  MeasurableSetCore.inter hs (MeasurableSetCore.compl ht)

end BTierLeanTreeMirror.NativeImports.Nativizer04.MeasurableSetCore
