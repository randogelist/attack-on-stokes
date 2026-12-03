import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Real.Basic

/-! B-Tier candidate · stage 0 · node 00 · uncompiled.
The data type and global witnesses must be instantiated by the native objects.
The measure space may use the completion of the fixed Borel law.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace StrongMeasureman.AllDimensions

inductive Domain where
  | torus
  | wholeSpace

abbrev Case := {d : ℕ // 2 ≤ d} × Domain
abbrev Viscosity := {ν : ℝ // 0 < ν}

/-- The selected global objects for one dimension, domain and viscosity. -/
structure Model (D : Type) where
  Witness : Type
  trace : Witness → D
  regular : Set D

def Model.admitted {D : Type} (M : Model D) : Set D := range M.trace

/-- Both soundness and probability one are required. -/
def FrontierAt {D : Type} [MeasurableSpace D] (μ : Measure D) (M : Model D) : Prop :=
  MeasurableSet M.admitted ∧ M.admitted ⊆ M.regular ∧ μ M.admitted = 1

/-- Common mass transfer used with either all-window or regular traces. -/
theorem full_of_null_gap {D : Type} [MeasurableSpace D]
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

end StrongMeasureman.AllDimensions
