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
/- N06: generic mass extension; original qualified names preserved; no canonical Measure carrier. Prepared source; no native receipt. -/
import BTierLeanTreeMirror.NativeImports.Nativizer02.OuterConstructorCore

open Set Filter Function MeasureTheory ENNReal Encodable
open scoped ENNReal Function BigOperators

noncomputable section
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureFoundation

section Extend

variable {α : Type*} {P : α → Prop}
variable (m : ∀ s : α, P s → ℝ≥0∞)

theorem extend_eq {s : α} (h : P s) : ConstructorCore.massExtend m s = m s h :=
  ConstructorCore.massExtend_eq m h

end Extend

section ExtendSet

variable {α : Type*} {P : Set α → Prop}
variable {m : ∀ s : Set α, P s → ℝ≥0∞}
variable (P0 : P ∅) (m0 : m ∅ P0 = 0)
variable (PU : ∀ ⦃f : ℕ → Set α⦄ (_hm : ∀ i, P (f i)), P (⋃ i, f i))
variable
  (mU :
    ∀ ⦃f : ℕ → Set α⦄ (hm : ∀ i, P (f i)),
      Pairwise (Disjoint on f) → m (⋃ i, f i) (PU hm) = ∑' i, m (f i) (hm i))

theorem extend_iUnion_nat {f : ℕ → Set α} (hm : ∀ i, P (f i))
    (mU : m (⋃ i, f i) (PU hm) = ∑' i, m (f i) (hm i)) :
    ConstructorCore.massExtend m (⋃ i, f i) = ∑' i, ConstructorCore.massExtend m (f i) :=
  (extend_eq _ _).trans <|
    mU.trans <| by
      congr with i
      rw [extend_eq]

include P0 m0 in
theorem extend_empty : ConstructorCore.massExtend m ∅ = 0 :=
  (extend_eq _ P0).trans m0

include P0 m0 PU mU in
theorem extend_iUnion {β} [Countable β] {f : β → Set α} (hd : Pairwise (Disjoint on f))
    (hm : ∀ i, P (f i)) : ConstructorCore.massExtend m (⋃ i, f i) = ∑' i, ConstructorCore.massExtend m (f i) := by
  cases nonempty_encodable β
  rw [← CountableCore.iUnion_decode₂, ← CountableCore.tsum_iUnion_decode₂]
  · exact
      extend_iUnion_nat PU (fun n => CountableCore.iUnion_decode₂_cases P0 hm)
        (mU _ (CountableCore.iUnion_decode₂_disjoint_on hd))
  · exact extend_empty P0 m0

end ExtendSet

end BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureFoundation
