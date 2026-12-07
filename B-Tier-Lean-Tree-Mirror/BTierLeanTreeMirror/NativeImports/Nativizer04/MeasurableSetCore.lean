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
import BTierLeanTreeMirror.NativeImports.Nativizer04.SigmaPredicateCore

open Set Encodable Function Equiv

set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer04.MeasurableSetCore

universe u v
variable {α : Type u} [m : MeasurableSpace α] {s t : Set α}

/-- The canonical sigma-algebra supplies precisely the native predicate laws. -/
def ofCanonical (M : MeasurableSpace α) : SigmaPredicateCore.SigmaPred α where
  accepts := @MeasurableSet α M
  empty_mem := MeasurableSpace.measurableSet_empty M
  compl_mem := fun s h => MeasurableSpace.measurableSet_compl M s h
  union_mem := fun f h => M.measurableSet_iUnion f h

/-- Pinned empty-set law, using the defining sigma-algebra field. -/
theorem empty : MeasurableSet (∅ : Set α) :=
  (ofCanonical m).empty_mem

/-- Pinned complement law, using the defining sigma-algebra field. -/
theorem compl (hs : MeasurableSet s) : MeasurableSet sᶜ :=
  (ofCanonical m).compl_mem s hs

/-- Pinned complement reversal through the local complement proof. -/
theorem of_compl (hs : MeasurableSet sᶜ) : MeasurableSet s :=
  (ofCanonical m).of_compl hs

/-- Natural-number specialization of the pinned countable union theorem. -/
theorem iUnion_nat {f : Nat → Set α} (h : ∀ i, MeasurableSet (f i)) :
    MeasurableSet (⋃ i, f i) :=
  (ofCanonical m).union_mem f h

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
    exact (ofCanonical m).iUnion_enum f e he h

/-- Pinned intersection proof, specialized to natural-number windows. -/
theorem iInter_nat {f : Nat → Set α} (h : ∀ i, MeasurableSet (f i)) :
    MeasurableSet (⋂ i, f i) :=
  (ofCanonical m).iInter_nat f h

/-- Pinned binary union proof, through the local countable-union law. -/
theorem union (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ∪ t) :=
  (ofCanonical m).union_mem₂ hs ht

/-- Pinned binary intersection proof, using the local complement/union laws. -/
theorem inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ t) :=
  (ofCanonical m).inter_mem hs ht

/-- Pinned set difference proof, using the local intersection/complement laws. -/
theorem diff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s \ t) :=
  (ofCanonical m).diff_mem hs ht

end BTierLeanTreeMirror.NativeImports.Nativizer04.MeasurableSetCore
