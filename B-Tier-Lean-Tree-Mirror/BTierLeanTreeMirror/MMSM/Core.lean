import BTierLeanTreeMirror.Core
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Real.Basic

/-!
# Canonical MMSM objects

This module is the manually merged replacement for the duplicated E0 and
ConditionalCore layers.  It fixes the per-cell model, the two-clause frontier,
and the common measure-transfer lemma used by both closure routes.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v

/-- The concrete viscosity convention used by the present B-Tier sources. -/
abbrev RealViscosity := {ν : ℝ // 0 < ν}

/-- Selected global witnesses, their exact initial readout, and ordinary
regularity for one dimension/domain/viscosity cell. -/
structure Model (D : Type u) where
  Witness : Type v
  trace : Witness → D
  regular : Set D

def Model.admitted {D : Type u} (M : Model D) : Set D := Set.range M.trace

/-- The MMSM frontier at one cell: exact-readout soundness plus full mass. -/
def FrontierAt {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (M : Model D) : Prop :=
  MeasurableSet M.admitted ∧ M.admitted ⊆ M.regular ∧ μ M.admitted = 1

/-- A raw witness realizes a datum within a finite certificate budget. -/
def traceWithin {W : Type u} {D : Type v}
    (read : W → D) (cost : W → Nat) (budget : Nat) (datum : D) : Prop :=
  ∃ w, read w = datum ∧ cost w ≤ budget

theorem traceWithin_mono {W : Type u} {D : Type v}
    {read : W → D} {cost : W → Nat} {i j : Nat} {datum : D}
    (hij : i ≤ j) :
    traceWithin read cost i datum → traceWithin read cost j datum :=
  fun ⟨w, hw, hi⟩ => ⟨w, hw, Nat.le_trans hi hij⟩

/-- Every realized trace is admitted at the budget of one realizing witness. -/
theorem exists_traceWithin_iff {W : Type u} {D : Type v}
    (read : W → D) (cost : W → Nat) (datum : D) :
    (∃ k, traceWithin read cost k datum) ↔ ∃ w, read w = datum :=
  ⟨fun ⟨_, w, hw, _⟩ => ⟨w, hw⟩,
   fun ⟨w, hw⟩ => ⟨cost w, w, hw, Nat.le_refl _⟩⟩

/-- Common probability transfer: a full set with only a null gap to the
selected admitted set gives full selected admission. -/
theorem full_of_null_gap {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] {W A : Set D}
    (hW : μ W = 1) (hgap : μ (W \ A) = 0) : μ A = 1 := by
  classical
  have hsub : W ⊆ A ∪ (W \ A) := by
    intro x hx
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr ⟨hx, ha⟩
  apply le_antisymm prob_le_one
  calc
    1 = μ W := hW.symm
    _ ≤ μ (A ∪ (W \ A)) := measure_mono hsub
    _ ≤ μ A + μ (W \ A) := measure_union_le _ _
    _ = μ A := by rw [hgap, add_zero]

/-- Sound full admission separates the two exceptional sets: physical
nonregularity and regular data missing a selected exact representative. -/
theorem frontier_null_exceptions {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model D)
    (h : FrontierAt μ M) :
    μ M.regularᶜ = 0 ∧ μ (M.regular \ M.admitted) = 0 := by
  obtain ⟨hA, hs, hfull⟩ := h
  have hcompl : μ M.admittedᶜ = 0 := (prob_compl_eq_zero_iff hA).2 hfull
  constructor
  · apply measure_mono_null _ hcompl
    intro a ha hadmitted
    exact ha (hs hadmitted)
  · apply measure_mono_null _ hcompl
    intro a ha
    exact ha.2

end BTierLeanTreeMirror.MMSM
