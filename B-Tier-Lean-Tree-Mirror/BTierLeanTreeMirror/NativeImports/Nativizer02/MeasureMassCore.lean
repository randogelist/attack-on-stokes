/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the accompanying LICENSE.
Upstream authors: Johannes Hölzl, Mario Carneiro, Yury Kudryashov.

Modified for attack-on-stokes, Nativizer 02, batch N02.2.
Declaration-level extraction, namespacing, and explicit proof-edge changes
from Mathlib4 db584cd6d46c92f209a44c0f1c829460d327499d.
Sources: OuterMeasure/Basic.lean, OuterMeasure/AE.lean,
OuterMeasure/Induced.lean, Measure/MeasureSpaceDef.lean,
Measure/NullMeasurable.lean, Measure/AEDisjoint.lean.

Canonical Mathlib structures, outer-measure fields, ENNReal and elementary
set/filter/encoding infrastructure remain the foundation. The selected
proof bodies below are local; no claim of full import independence.
Batch N02.3 additionally localizes countable encoding and the measurable-hull
choice; its actual hull is now project-owned, not the canonical Mathlib
choice function. Public MMSM caller statements are unchanged.
PREPARED_UNCOMPILED.
-/
/- N06: ordinary measure mass and countable additivity; excludes the null-measurable hull layer. Prepared source; no native receipt. -/
import BTierLeanTreeMirror.NativeImports.Nativizer02.MassExtensionCore
import BTierLeanTreeMirror.NativeImports.Nativizer04.MeasurableSetCore
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

open Set Filter Function MeasureTheory Measure ENNReal Encodable
open scoped ENNReal Function BigOperators

noncomputable section
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureFoundation

section Outer

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}

theorem measure_empty : μ ∅ = 0 := μ.toOuterMeasure.empty

theorem measure_mono (h : s ⊆ t) : μ s ≤ μ t :=
  μ.toOuterMeasure.mono h

theorem measure_mono_null (h : s ⊆ t) (ht : μ t = 0) : μ s = 0 :=
  eq_bot_mono (measure_mono h) ht

theorem measure_iUnion_le [Countable ι] (s : ι → Set α) : μ (⋃ i, s i) ≤ ∑' i, μ (s i) :=
  CountableCore.outerMeasure_iUnion_le μ.toOuterMeasure s

theorem measure_biUnion_le {I : Set ι} (μ : Measure α) (hI : I.Countable) (s : ι → Set α) :
    μ (⋃ i ∈ I, s i) ≤ ∑' i : I, μ (s i) := by
  have := hI.to_subtype
  rw [biUnion_eq_iUnion]
  apply measure_iUnion_le

theorem measure_biUnion_finset_le (I : Finset ι) (s : ι → Set α) :
    μ (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, μ (s i) :=
  (measure_biUnion_le μ I.countable_toSet s).trans_eq <| I.tsum_subtype (μ <| s ·)

theorem measure_iUnion_fintype_le [Fintype ι] (μ : Measure α) (s : ι → Set α) :
    μ (⋃ i, s i) ≤ ∑ i, μ (s i) := by
  simpa using measure_biUnion_finset_le Finset.univ s

theorem measure_union_le (s t : Set α) : μ (s ∪ t) ≤ μ s + μ t := by
  simpa [union_eq_iUnion] using measure_iUnion_fintype_le μ (cond · s t)

theorem measure_biUnion_null_iff {I : Set ι} (hI : I.Countable) {s : ι → Set α} :
    μ (⋃ i ∈ I, s i) = 0 ↔ ∀ i ∈ I, μ (s i) = 0 := by
  refine ⟨fun h i hi ↦ measure_mono_null (subset_biUnion_of_mem hi) h, fun h ↦ ?_⟩
  have _ := hI.to_subtype
  simpa [h] using measure_iUnion_le (μ := μ) fun x : I ↦ s x

end Outer

section CountableAdditivity

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

theorem measure_eq_extend (hs : MeasurableSet s) :
    μ s = ConstructorCore.massExtend (fun t (_ht : MeasurableSet t) => μ t) s := by
  rw [extend_eq]
  exact hs

theorem measure_iUnion {m0 : MeasurableSpace α} {μ : Measure α} [Countable ι] {f : ι → Set α}
    (hn : Pairwise (Disjoint on f)) (h : ∀ i, MeasurableSet (f i)) :
    μ (⋃ i, f i) = ∑' i, μ (f i) := by
  rw [measure_eq_extend (μ := μ) (Nativizer04.MeasurableSetCore.iUnion_countable h)]
  refine (extend_iUnion (m := fun t (_ : MeasurableSet t) => μ t)
    Nativizer04.MeasurableSetCore.empty μ.empty
    (fun ⦃g⦄ hg => Nativizer04.MeasurableSetCore.iUnion_nat (f := g) hg)
    (fun ⦃g⦄ hg hd => μ.m_iUnion (f := g) hg hd) hn h).trans ?_
  exact tsum_congr fun i => extend_eq (fun t (_ : MeasurableSet t) => μ t) (h i)

end CountableAdditivity

end BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureFoundation
