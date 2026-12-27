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
/- N07: ordinary almost-everywhere congruence, isolated from the null-measurable hull layer. Prepared source; no native receipt. -/
import BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureMassCore
import BTierLeanTreeMirror.NativeImports.Nativizer02.OuterNullCore

open Set Filter Function MeasureTheory Measure ENNReal Encodable
open scoped ENNReal Function BigOperators

noncomputable section
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureFoundation

section Outer

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}

theorem ae_eq_empty : s =ᵐ[μ] (∅ : Set α) ↔ μ s = 0 :=
  eventuallyEq_empty.trans <| by simp only [ae_iff, Classical.not_not, ofPred_mem_eq]

theorem ae_le_set : s ≤ᵐ[μ] t ↔ μ (s \ t) = 0 :=
  calc
    s ≤ᵐ[μ] t ↔ ∀ᵐ x ∂μ, x ∈ s → x ∈ t := Iff.rfl
    _ ↔ μ (s \ t) = 0 := by simp [ae_iff]; rfl

/-- Exact receiver: the original AE filter equality is equality modulo
the actual outer-measure null ideal. -/
theorem ae_eq_iff_native :
    s =ᵐ[μ] t ↔ (OuterNullCore.ofOuterMeasure μ.toOuterMeasure).AEEq s t := by
  change (s =ᵐ[μ] t) ↔ μ (s \ t) = 0 ∧ μ (t \ s) = 0
  have forward := ae_le_set (μ := μ) (s := s) (t := t)
  have backward := ae_le_set (μ := μ) (s := t) (t := s)
  constructor
  · intro h
    exact ⟨forward.mp h.le, backward.mp h.symm.le⟩
  · rintro ⟨hst, hts⟩
    exact (forward.mpr hst).antisymm (backward.mpr hts)

theorem ae_eq_compl (h : s =ᵐ[μ] t) : (sᶜ : Set α) =ᵐ[μ] tᶜ :=
  (ae_eq_iff_native (μ := μ)).2
    ((OuterNullCore.ofOuterMeasure μ.toOuterMeasure).aeEq_compl
      ((ae_eq_iff_native (μ := μ)).1 h))

theorem ae_eq_iUnion_countable [Countable ι] {f g : ι → Set α}
    (h : ∀ i, f i =ᵐ[μ] g i) : (⋃ i, f i) =ᵐ[μ] ⋃ i, g i :=
  (ae_eq_iff_native (μ := μ)).2
    (OuterNullCore.aeEq_iUnion_countable μ.toOuterMeasure
      (fun i => (ae_eq_iff_native (μ := μ)).1 (h i)))

theorem sdiff_ae_eq_self : (s \ t : Set α) =ᵐ[μ] s ↔ μ (s ∩ t) = 0 :=
  (ae_eq_iff_native (μ := μ)).trans
    ((OuterNullCore.ofOuterMeasure μ.toOuterMeasure).aeEq_remove_iff (s := s) (t := t))

theorem sdiff_null_ae_eq_self (ht : μ t = 0) : (s \ t : Set α) =ᵐ[μ] s :=
  sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right ht)

theorem measure_mono_ae (H : s ≤ᵐ[μ] t) : μ s ≤ μ t :=
  calc
    μ s ≤ μ (s ∪ t) := measure_mono subset_union_left
    _ = μ (t ∪ s \ t) := by rw [union_sdiff_self, Set.union_comm]
    _ ≤ μ t + μ (s \ t) := measure_union_le _ _
    _ = μ t := by rw [ae_le_set.1 H, add_zero]

theorem measure_congr (H : s =ᵐ[μ] t) : μ s = μ t :=
  le_antisymm (measure_mono_ae H.le) (measure_mono_ae H.symm.le)

end Outer

end BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureFoundation
