/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the accompanying file LICENSE.
Upstream authors: Johannes Hölzl, Mario Carneiro, Yury Kudryashov.

Modified for attack-on-stokes, Nativizer 02:
declaration-level extraction and namespace isolation from Mathlib4
db584cd6d46c92f209a44c0f1c829460d327499d.
Sources: MeasureTheory/Measure/NullMeasurable.lean,
MeasureTheory/Measure/MeasureSpace.lean,
MeasureTheory/Measure/Typeclasses/Probability.lean and
MeasureTheory/Measure/Typeclasses/Finite.lean.

The canonical Mathlib measure and probability typeclass are retained for ABI
compatibility; the selected proof chain is reproduced below. This is a source
candidate, not a native compiler receipt or a Mathlib-free library.
-/
import BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureFoundation
import BTierLeanTreeMirror.NativeImports.Nativizer02.NormalizedMassCore
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open Filter Set Function MeasureTheory Measure ENNReal
open scoped ENNReal Function

set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.ProbabilityMass

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}

/-- Pinned NullMeasurable.exists_subordinate_pairwise_disjoint, namespaced. -/
theorem exists_subordinate_pairwise_disjoint [Countable ι] {s : ι → Set α}
    (h : ∀ i, NullMeasurableSet (s i) μ) (hd : Pairwise (AEDisjoint μ on s)) :
    ∃ t : ι → Set α,
      (∀ i, t i ⊆ s i) ∧
        (∀ i, s i =ᵐ[μ] t i) ∧ (∀ i, MeasurableSet (t i)) ∧ Pairwise (Disjoint on t) := by
  choose t ht_sub htm ht_eq using fun i => MeasureFoundation.exists_measurable_subset_ae_eq (h i)
  rcases MeasureFoundation.exists_null_pairwise_disjoint_sdiff hd with ⟨u, hum, hu₀, hud⟩
  exact
    ⟨fun i => t i \ u i, fun i => sdiff_subset.trans (ht_sub _), fun i =>
      (ht_eq _).symm.trans (MeasureFoundation.sdiff_null_ae_eq_self (hu₀ i)).symm, fun i => (htm i).diff (hum i),
      hud.mono fun i j h =>
        h.mono (sdiff_subset_sdiff_left (ht_sub i)) (sdiff_subset_sdiff_left (ht_sub j))⟩

/-- Pinned NullMeasurable.measure_iUnion₀; uses the local subordinate-family proof.
Ordinary countable additivity now uses the local MeasureFoundation proof. -/
theorem measure_iUnion₀ [Countable ι] {f : ι → Set α} (hd : Pairwise (AEDisjoint μ on f))
    (h : ∀ i, NullMeasurableSet (f i) μ) : μ (⋃ i, f i) = ∑' i, μ (f i) := by
  rcases ProbabilityMass.exists_subordinate_pairwise_disjoint h hd with ⟨t, _ht_sub, ht_eq, htm, htd⟩
  calc
    μ (⋃ i, f i) = μ (⋃ i, t i) := MeasureFoundation.measure_congr (MeasureFoundation.ae_eq_iUnion_countable ht_eq)
    _ = ∑' i, μ (t i) := MeasureFoundation.measure_iUnion htd htm
    _ = ∑' i, μ (f i) := tsum_congr fun i => MeasureFoundation.measure_congr (ht_eq _).symm

/-- Pinned NullMeasurable.measure_union₀_aux, with the local countable-union proof. -/
theorem measure_union₀_aux (hs : NullMeasurableSet s μ) (ht : NullMeasurableSet t μ)
    (hd : AEDisjoint μ s t) : μ (s ∪ t) = μ s + μ t := by
  rw [union_eq_iUnion, ProbabilityMass.measure_iUnion₀, tsum_fintype, Fintype.sum_bool, cond, cond]
  exacts [pairwise_on_bool.mpr hd, fun b ↦ Bool.casesOn b ht hs]

/-- Adapted from NullMeasurable.measure_add_measure_compl₀.
Both sets are null measurable, so use the local two-null-measurable-set lemma. -/
theorem measure_add_measure_compl₀ (hs : NullMeasurableSet s μ) :
    μ s + μ sᶜ = μ univ := by
  rw [← ProbabilityMass.measure_union₀_aux hs hs.compl aedisjoint_compl_right, union_compl_self]

/-- Pinned MeasureSpace.measure_compl₀, using local complement additivity. -/
theorem measure_compl₀ (h : NullMeasurableSet s μ) (hs : μ s ≠ ∞) :
    μ sᶜ = μ Set.univ - μ s := by
  exact (Nativizer04.ENNRealCore.cancel_of_ne hs).eq_tsub_of_add_eq
    (by rw [add_comm]; exact ProbabilityMass.measure_add_measure_compl₀ h)

/-- Probability.prob_le_one specialized to the caller's probability typeclass.
The normalization field replaces the upstream zero-or-probability case split. -/
theorem prob_le_one [IsProbabilityMeasure μ] : μ s ≤ 1 :=
  NormalizedMassCore.mass_le_one μ.toOuterMeasure IsProbabilityMeasure.measure_univ s

/-- Pinned Probability.one_le_prob_iff, specialized to probability measures. -/
theorem one_le_prob_iff [IsProbabilityMeasure μ] : 1 ≤ μ s ↔ μ s = 1 :=
  NormalizedMassCore.one_le_mass_iff μ.toOuterMeasure IsProbabilityMeasure.measure_univ s

/-- Finite.measure_ne_top adapted to use the local probability bound. -/
theorem measure_ne_top (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) :
    μ s ≠ ∞ :=
  NormalizedMassCore.mass_ne_top μ.toOuterMeasure IsProbabilityMeasure.measure_univ s

/-- Pinned Probability.prob_compl_eq_one_sub₀, using local finite/complement lemmas. -/
theorem prob_compl_eq_one_sub₀ [IsProbabilityMeasure μ] (h : NullMeasurableSet s μ) :
    μ sᶜ = 1 - μ s := by
  exact NormalizedMassCore.complement_eq μ.toOuterMeasure IsProbabilityMeasure.measure_univ s
    (ProbabilityMass.measure_add_measure_compl₀ h)

/-- Pinned Probability.prob_compl_eq_zero_iff₀, with its local helper chain. -/
theorem prob_compl_eq_zero_iff₀ [IsProbabilityMeasure μ] (hs : NullMeasurableSet s μ) :
    μ sᶜ = 0 ↔ μ s = 1 := by
  exact NormalizedMassCore.complement_null_iff μ.toOuterMeasure IsProbabilityMeasure.measure_univ s
    (ProbabilityMass.measure_add_measure_compl₀ hs)

/-- Measurable-set endpoint. Use the local null-measurable version explicitly
instead of relying on the upstream simp lemma. -/
theorem prob_compl_eq_zero_iff [IsProbabilityMeasure μ] (hs : MeasurableSet s) :
    μ sᶜ = 0 ↔ μ s = 1 :=
  ProbabilityMass.prob_compl_eq_zero_iff₀ hs.nullMeasurableSet

end BTierLeanTreeMirror.NativeImports.Nativizer02.ProbabilityMass
