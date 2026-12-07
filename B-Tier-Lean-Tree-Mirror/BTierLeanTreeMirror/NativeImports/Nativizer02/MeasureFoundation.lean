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
/- N06: null-measurable and almost-everywhere facade; ordinary mass and generic extension are imported. Prepared source; no native receipt. -/
import BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureMassCore
import BTierLeanTreeMirror.NativeImports.Nativizer02.HullCore
import Mathlib.MeasureTheory.Measure.NullMeasurable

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

set_option backward.isDefEq.respectTransparency false in
theorem sdiff_ae_eq_self : (s \ t : Set α) =ᵐ[μ] s ↔ μ (s ∩ t) = 0 := by
  simp [eventuallyLE_antisymm_iff, ae_le_set]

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

open scoped Classical in
irreducible_def toMeasurable (μ : Measure α) (s : Set α) : Set α :=
  if h : ∃ t, t ⊇ s ∧ MeasurableSet t ∧ t =ᵐ[μ] s then h.choose else
    if h' : ∃ t, t ⊇ s ∧ MeasurableSet t ∧
      ∀ u, MeasurableSet u → μ (t ∩ u) = μ (s ∩ u) then h'.choose
    else (HullCore.exists_measurable_superset μ s).choose

theorem subset_toMeasurable (μ : Measure α) (s : Set α) : s ⊆ toMeasurable μ s := by
  rw [MeasureFoundation.toMeasurable_def]; split_ifs with hs h's
  exacts [hs.choose_spec.1, h's.choose_spec.1, (HullCore.exists_measurable_superset μ s).choose_spec.1]

theorem measurableSet_toMeasurable (μ : Measure α) (s : Set α) :
    MeasurableSet (toMeasurable μ s) := by
  rw [MeasureFoundation.toMeasurable_def]; split_ifs with hs h's
  exacts [hs.choose_spec.2.1, h's.choose_spec.2.1,
          (HullCore.exists_measurable_superset μ s).choose_spec.2.1]

theorem measure_toMeasurable (s : Set α) : μ (toMeasurable μ s) = μ s := by
  rw [MeasureFoundation.toMeasurable_def]; split_ifs with hs h's
  · exact measure_congr hs.choose_spec.2.2
  · simpa only [inter_univ] using h's.choose_spec.2.2 univ MeasurableSet.univ
  · exact (HullCore.exists_measurable_superset μ s).choose_spec.2.2

theorem exists_measurable_superset_ae_eq (h : NullMeasurableSet s μ) :
    ∃ t ⊇ s, MeasurableSet t ∧ t =ᵐ[μ] s := by
  rcases h with ⟨t, htm, hst⟩
  refine ⟨t ∪ toMeasurable μ (s \ t), ?_, htm.union (measurableSet_toMeasurable _ _), ?_⟩
  · exact sdiff_subset_iff.1 (subset_toMeasurable _ _)
  · have : toMeasurable μ (s \ t) =ᵐ[μ] (∅ : Set α) := by
      rw [ae_eq_empty, measure_toMeasurable, ae_le_set.1 hst.le]
    simpa only [union_empty] using hst.symm.union this

theorem toMeasurable_ae_eq (h : NullMeasurableSet s μ) : toMeasurable μ s =ᵐ[μ] s := by
  rw [MeasureFoundation.toMeasurable_def, dif_pos (exists_measurable_superset_ae_eq h)]
  exact (exists_measurable_superset_ae_eq h).choose_spec.2.2

theorem compl_toMeasurable_compl_ae_eq (h : NullMeasurableSet s μ) : (toMeasurable μ sᶜ)ᶜ =ᵐ[μ] s :=
  Iff.mpr ae_eq_set_compl <| toMeasurable_ae_eq h.compl

theorem exists_measurable_subset_ae_eq (h : NullMeasurableSet s μ) :
    ∃ t ⊆ s, MeasurableSet t ∧ t =ᵐ[μ] s :=
  ⟨(toMeasurable μ sᶜ)ᶜ, compl_subset_comm.2 <| subset_toMeasurable _ _,
    (measurableSet_toMeasurable _ _).compl, compl_toMeasurable_compl_ae_eq h⟩

theorem exists_null_pairwise_disjoint_sdiff [Countable ι] {s : ι → Set α}
    (hd : Pairwise (AEDisjoint μ on s)) : ∃ t : ι → Set α, (∀ i, MeasurableSet (t i)) ∧
    (∀ i, μ (t i) = 0) ∧ Pairwise (Disjoint on fun i => s i \ t i) := by
  refine ⟨fun i => toMeasurable μ (s i ∩ ⋃ j ∈ ({i}ᶜ : Set ι), s j), fun i =>
    measurableSet_toMeasurable _ _, fun i => ?_, ?_⟩
  · simp only [measure_toMeasurable, inter_iUnion]
    exact (measure_biUnion_null_iff <| to_countable _).2 fun j hj => hd (Ne.symm hj)
  · simp only [Pairwise, disjoint_left, onFun, Set.mem_sdiff, not_and, and_imp, Classical.not_not]
    intro i j hne x hi hU hj
    replace hU : x ∉ s i ∩ iUnion fun j ↦ iUnion fun _ ↦ s j :=
      fun h ↦ hU (subset_toMeasurable _ _ h)
    simp only [mem_inter_iff, mem_iUnion, not_and, not_exists] at hU
    exact (hU hi j hne.symm hj).elim

end Outer

end BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureFoundation
