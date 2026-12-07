/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the accompanying LICENSE.
Upstream authors: Johannes Hölzl, Mario Carneiro.
Modified for attack-on-stokes, Nativizer 02, batch N02.5.
Pinned Mathlib4: db584cd6d46c92f209a44c0f1c829460d327499d.
Sources: MeasureTheory/OuterMeasure/OfFunction.lean and
MeasureTheory/OuterMeasure/Induced.lean.

N05 compatibility facade. The actual extension and countable-cover
constructors live in OuterConstructorCore; the original qualified names
remain in ConstructorCore. Only this compatibility facade imports the
canonical induced-measure and measure-space layer. PREPARED_UNCOMPILED.
-/
import BTierLeanTreeMirror.NativeImports.Nativizer02.OuterConstructorCore
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

open Set Function Filter MeasureTheory OuterMeasure ENNReal
open scoped NNReal ENNReal Topology Function BigOperators

noncomputable section
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.ConstructorCore

section Extension
variable {α : Type*} {P : α → Prop}

theorem massExtend_eq_mathlib (m : ∀ s : α, P s → ℝ≥0∞) :
    massExtend m = MeasureTheory.extend m :=
  rfl

end Extension

section Outer
variable {α : Type*}

/-- Compatibility is definitional: the two constructors have the same
value function and all remaining fields are proofs. -/
theorem ofFunctionNative_eq_mathlib (m : Set α → ℝ≥0∞) (m_empty : m ∅ = 0) :
    ofFunctionNative m m_empty = OuterMeasure.ofFunction m m_empty :=
  rfl

theorem inducedNative_eq_mathlib {P : Set α → Prop} (m : ∀ s : Set α, P s → ℝ≥0∞)
    (P0 : P ∅) (m0 : m ∅ P0 = 0) :
    inducedNative m P0 m0 = MeasureTheory.inducedOuterMeasure m P0 m0 :=
  rfl

/-- Pinned OuterMeasure.trim, using the local induced constructor. -/
def trimNative [MeasurableSpace α] (m : OuterMeasure α) : OuterMeasure α :=
  inducedNative (P := MeasurableSet) (fun s _ => m s) MeasurableSet.empty m.empty

theorem trimNative_eq_mathlib [MeasurableSpace α] (m : OuterMeasure α) :
    trimNative m = m.trim :=
  rfl

end Outer

end BTierLeanTreeMirror.NativeImports.Nativizer02.ConstructorCore
