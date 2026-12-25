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
/- N07: null-measurable hull facade; ordinary mass and AE congruence are imported. Prepared source; no native receipt. -/
import BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureAECore
import BTierLeanTreeMirror.NativeImports.Nativizer02.HullCore
import Mathlib.MeasureTheory.Measure.NullMeasurable

open Set Filter Function MeasureTheory Measure ENNReal Encodable
open scoped ENNReal Function BigOperators

noncomputable section
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureFoundation

section Outer

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}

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
  by
    filter_upwards [toMeasurable_ae_eq h.compl] with x hx
    change (x ∉ toMeasurable μ sᶜ) = (x ∈ s)
    change (x ∈ toMeasurable μ sᶜ) = (x ∈ sᶜ) at hx
    rw [hx]
    simp only [Set.mem_compl_iff, not_not]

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
