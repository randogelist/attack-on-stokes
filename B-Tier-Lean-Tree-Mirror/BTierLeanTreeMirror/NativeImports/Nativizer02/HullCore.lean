/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the accompanying LICENSE.
Upstream authors: Johannes Hölzl, Mario Carneiro.

Modified for attack-on-stokes, Nativizer 02, batch N02.3.
Pinned Mathlib4: db584cd6d46c92f209a44c0f1c829460d327499d.
Sources: MeasureTheory/OuterMeasure/Induced.lean and
MeasureTheory/Measure/MeasureSpaceDef.lean.
The measurable-hull approximation and trim reduction are copied proof
bodies, with the local countable subadditivity proof as an input.
Batch N02.4 uses local induced-measure comparison and infimum proofs.
Batch N02.5 routes the trim proofs through local constructors, with explicit
compatibility at the canonical measure interface.
PREPARED_UNCOMPILED.
-/
import BTierLeanTreeMirror.NativeImports.Nativizer02.InducedCore
import BTierLeanTreeMirror.NativeImports.Nativizer02.ConstructorCore

open Set Filter Function MeasureTheory Measure ENNReal
open scoped ENNReal Topology Function BigOperators

set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.HullCore

variable {α : Type*} [MeasurableSpace α]

theorem outerMeasure_le_trim (m : OuterMeasure α) : m ≤ m.trim := by
  rw [← ConstructorCore.trimNative_eq_mathlib m]
  exact InducedCore.le_inducedOuterMeasure.2 fun _ _ ↦ le_rfl

/-- Pinned OuterMeasure.trim_eq_iInf, with local subadditivity. -/
theorem outerMeasure_trim_eq_iInf (m : OuterMeasure α) (s : Set α) :
    m.trim s = ⨅ (t) (_ : s ⊆ t) (_ : MeasurableSet t), m t := by
  rw [← ConstructorCore.trimNative_eq_mathlib m]
  simp +singlePass only [iInf_comm]
  exact
    InducedCore.inducedOuterMeasure_eq_iInf MeasurableSet.iUnion
      (fun f _ => CountableCore.outerMeasure_iUnion_le m f)
      (fun _ _ _ _ h => m.mono h) s

theorem exists_measurable_superset_eq_trim (m : OuterMeasure α) (s : Set α) :
    ∃ t, s ⊆ t ∧ MeasurableSet t ∧ m t = m.trim s := by
  simp only [outerMeasure_trim_eq_iInf]; set ms := ⨅ (t : Set α) (_ : s ⊆ t) (_ : MeasurableSet t), m t
  by_cases hs : ms = ∞
  · simp only [hs]
    simp only [iInf_eq_top, ms] at hs
    exact ⟨univ, subset_univ s, MeasurableSet.univ, hs _ (subset_univ s) MeasurableSet.univ⟩
  · have : ∀ r > ms, ∃ t, s ⊆ t ∧ MeasurableSet t ∧ m t < r := by
      intro r hs
      have : ∃ t, MeasurableSet t ∧ s ⊆ t ∧ m t < r := by simpa [ms, iInf_lt_iff] using hs
      rcases this with ⟨t, hmt, hin, hlt⟩
      exists t
    have : ∀ n : ℕ, ∃ t, s ⊆ t ∧ MeasurableSet t ∧ m t < ms + (n : ℝ≥0∞)⁻¹ := by
      intro n
      refine this _ (ENNReal.lt_add_right hs ?_)
      simp
    choose t hsub hm hm' using this
    refine ⟨⋂ n, t n, subset_iInter hsub, MeasurableSet.iInter hm, ?_⟩
    have : Tendsto (fun n : ℕ => ms + (n : ℝ≥0∞)⁻¹) atTop (𝓝 (ms + 0)) :=
      tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero
    rw [add_zero] at this
    refine le_antisymm (ge_of_tendsto' this fun n => ?_) ?_
    · exact le_trans (m.mono <| iInter_subset t n) (hm' n).le
    · refine iInf_le_of_le (⋂ n, t n) ?_
      refine iInf_le_of_le (subset_iInter hsub) ?_
      exact iInf_le _ (MeasurableSet.iInter hm)

theorem measure_trimmed (μ : Measure α) :
    μ.toOuterMeasure.trim = μ.toOuterMeasure :=
  le_antisymm μ.trim_le (outerMeasure_le_trim μ.toOuterMeasure)

theorem measure_eq_trim {μ : Measure α} (s : Set α) :
    μ s = μ.toOuterMeasure.trim s := by
  rw [measure_trimmed μ, μ.coe_toOuterMeasure]

/-- Pinned MeasureSpaceDef.exists_measurable_superset, using the local
approximation proof instead of the upstream endpoint. -/
theorem exists_measurable_superset (μ : Measure α) (s : Set α) :
    ∃ t, s ⊆ t ∧ MeasurableSet t ∧ μ t = μ s := by
  simpa only [← measure_eq_trim] using!
    exists_measurable_superset_eq_trim μ.toOuterMeasure s

end BTierLeanTreeMirror.NativeImports.Nativizer02.HullCore
