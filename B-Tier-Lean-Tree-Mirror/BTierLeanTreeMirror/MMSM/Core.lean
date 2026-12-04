import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Real.Basic

/-!
# MMSM core

The final B-Tier target is indexed by every finite dimension at least two,
both native domains, and every positive viscosity.  One probability law is
fixed per dimension and domain before viscosity is varied.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v

inductive Domain where
  | torus
  | wholeSpace
deriving DecidableEq, Repr

structure Case where
  dimension : Nat
  dimensionAtLeastTwo : 2 ≤ dimension
  domain : Domain

abbrev RealViscosity := {ν : ℝ // 0 < ν}

/-- Selected global witnesses, their exact initial readout, and ordinary
regularity for one dimension/domain/viscosity cell. -/
structure Model (D : Type u) where
  Witness : Type v
  trace : Witness → D
  regular : Set D

def Model.admitted {D : Type u} (M : Model D) : Set D := Set.range M.trace

/-- Sound exact admission with probability one under the fixed law. -/
def FrontierAt {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (M : Model D) : Prop :=
  MeasurableSet M.admitted ∧ M.admitted ⊆ M.regular ∧ μ M.admitted = 1

/-- A full set with only a null gap to the selected admitted set transfers
probability one to selected admission. -/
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
    _ ≤ μ A + μ (W \ A) := by apply measure_union_le
    _ = μ A := by rw [hgap, add_zero]

/-- Sound full admission makes both exceptional sets null: physical
nonregularity and regular data without a selected exact representative. -/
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
