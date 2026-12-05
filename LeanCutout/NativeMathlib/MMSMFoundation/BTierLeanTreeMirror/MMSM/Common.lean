import BTierLeanTreeMirror.NativeImports.Nativizer02.ProbabilityMass
import Mathlib.Data.Real.Basic
import BTierLeanTreeMirror.NativeImports.Nativizer05.IndexedSetCore

/-!
# MMSM common and native endpoint

This module fixes the common cell model, selected trace image, native exact-readout
soundness interface, full-mass boundary, and exceptional-set consequences.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v w

inductive Domain where
  | torus
  | wholeSpace

abbrev Case := {d : Nat // 2 ≤ d} × Domain
abbrev RealViscosity := {ν : ℝ // 0 < ν}

/-- Selected global witnesses, exact initial readout, and ordinary regularity
for one dimension/domain/viscosity cell. -/
structure Model (D : Type u) where
  Witness : Type v
  trace : Witness → D
  regular : Set D

def Model.admitted {D : Type u} (M : Model D) : Set D := NativeImports.Nativizer05.IndexedSetCore.range M.trace

/-- Load-bearing native order inside the selected global model:
M4 → M3 → M1/M2, with soundness supplied by the exact readout. -/
structure NativeSpine {D : Type u} (M : Model.{u,v} D) where
  m4 : Prop
  m3 : Prop
  m1m2 : Prop
  m4Evidence : m4
  readout : m4 → m3
  represent : m3 → m1m2
  sound : m3 → M.admitted ⊆ M.regular

theorem NativeSpine.soundness {D : Type u} {M : Model.{u,v} D}
    (S : NativeSpine M) : M.admitted ⊆ M.regular :=
  S.sound (S.readout S.m4Evidence)

/-- Sound exact admission with probability one under the fixed law. -/
def FrontierAt {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (M : Model D) : Prop :=
  MeasurableSet M.admitted ∧ M.admitted ⊆ M.regular ∧ μ M.admitted = 1

/-- Both analytical branches are consumed only through full selected mass. -/
abbrev CoverageRoute {D : Type u} [MeasurableSpace D]
    (μ : Measure D) (M : Model.{u,v} D) : Prop :=
  μ M.admitted = 1

/-- Transfer full mass across a null gap. -/
theorem full_of_null_gap {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] {W A : Set D}
    (hW : μ W = 1) (hgap : μ (W \ A) = 0) : μ A = 1 := by
  classical
  have hsub : W ⊆ A ∪ (W \ A) :=
    NativeImports.Nativizer05.IndexedSetCore.subset_union_diff W A
  apply le_antisymm NativeImports.Nativizer02.ProbabilityMass.prob_le_one
  calc
    1 = μ W := hW.symm
    _ ≤ μ (A ∪ (W \ A)) := measure_mono hsub
    _ ≤ μ A + μ (W \ A) := by apply measure_union_le
    _ = μ A := by rw [hgap, add_zero]

/-- A proved frontier separates the physical and representation exceptions. -/
theorem frontier_null_exceptions {D : Type u} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ] (M : Model D)
    (h : FrontierAt μ M) :
    μ M.regularᶜ = 0 ∧ μ (M.regular \ M.admitted) = 0 := by
  obtain ⟨hA, hs, hfull⟩ := h
  have hcompl : μ M.admittedᶜ = 0 := (NativeImports.Nativizer02.ProbabilityMass.prob_compl_eq_zero_iff hA).2 hfull
  constructor
  · exact measure_mono_null
      (NativeImports.Nativizer05.IndexedSetCore.compl_subset_compl hs) hcompl
  · exact measure_mono_null
      (NativeImports.Nativizer05.IndexedSetCore.diff_subset_compl M.regular M.admitted) hcompl

end BTierLeanTreeMirror.MMSM
