/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Authors: Johannes Hölzl, Yury Kudryashov.
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro, Johannes Hölzl.
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Authors: Floris van Doorn.
Released under Apache 2.0 as described in the accompanying LICENSE.

Modified for attack-on-stokes, Nativizer 04, batch N04.5.
Pinned Mathlib revision: db584cd6d46c92f209a44c0f1c829460d327499d.
Sources: Data/ENNReal/Operations.lean,
Algebra/Order/Monoid/Unbundled/WithTop.lean,
Algebra/Order/Sub/Defs.lean and Algebra/Order/Sub/Unbundled/Basic.lean.
The original finite cancellation proof and subtraction lemmas are specialized
to ENNReal, given local names and wired to the local indexed order core.
The bounded branch of ENNReal.sub_iSup is specialized to Nat and a = 1.
Canonical ENNReal, WithTop operations and elementary ordered-subtraction
laws are retained. N03 imports ENNReal.Basic rather than Operations:
the WithTop cancellation and ordered-subtraction proofs use lower-level
lemmas. Prepared source only, not a compiler receipt.
-/
import Mathlib.Data.ENNReal.Basic
import BTierLeanTreeMirror.NativeImports.Nativizer04.CompleteLatticeCore

open ENNReal
open scoped ENNReal

set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer04.ENNRealCore

/-- Finite left-addition cancellation, specialized from WithTop. -/
theorem cancel_of_ne {a : ℝ≥0∞} (h : a ≠ ∞) : AddLECancellable a :=
  fun _b _c ↦ WithTop.le_of_add_le_add_left h

/-- Pinned ENNReal.sub_eq_top_iff, using the underlying WithTop proof. -/
theorem sub_eq_top_iff {a b : ℝ≥0∞} :
    a - b = ∞ ↔ a = ∞ ∧ b ≠ ∞ :=
  WithTop.sub_eq_top_iff

/-- Pinned ENNReal.sub_ne_top, redirected to the local preceding identity. -/
theorem sub_ne_top {a b : ℝ≥0∞} (ha : a ≠ ∞) : a - b ≠ ∞ :=
  mt ENNRealCore.sub_eq_top_iff.mp <| mt And.left ha

/-- The pinned ordered-subtraction lower bound at ENNReal. -/
theorem le_add_tsub (a b : ℝ≥0∞) : a ≤ b + (a - b) :=
  tsub_le_iff_left.mp le_rfl

/-- The elementary antitonicity of subtraction in its second argument. -/
theorem tsub_le_tsub_left {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) :
    c - b ≤ c - a := by
  apply tsub_le_iff_left.mpr
  exact (ENNRealCore.le_add_tsub c a).trans (add_le_add_left h _)

/-- Pinned cancellation-based inequality, with the local cancellation proof. -/
theorem le_sub_of_add_le_left {a b c : ℝ≥0∞} (ha : a ≠ ∞) :
    a + b ≤ c → b ≤ c - a :=
  fun h => (ENNRealCore.cancel_of_ne ha) <| h.trans (ENNRealCore.le_add_tsub c a)

/-- Pinned addition/subtraction inequality with its two elementary steps explicit. -/
theorem add_le_of_le_tsub_right_of_le {a b c : ℝ≥0∞}
    (h : b ≤ c) (h2 : a ≤ c - b) : a + b ≤ c := by
  calc
    a + b ≤ (c - b) + b := add_le_add_left h2 b
    _ = c := tsub_add_cancel_of_le h

/-- Pinned ENNReal.sub_sub_cancel using the two local finite-input lemmas. -/
theorem sub_sub_cancel {a b : ℝ≥0∞} (h : a ≠ ∞) (h2 : b ≤ a) :
    a - (a - b) = b :=
  (ENNRealCore.cancel_of_ne <| ENNRealCore.sub_ne_top h).tsub_tsub_cancel_of_le h2

/-- The bounded Nat-indexed complement identity used in window continuity. -/
theorem one_sub_iSup {f : ℕ → ℝ≥0∞} (h : ∀ i, f i ≤ 1) :
    (1 - ⨆ i, f i) = ⨅ i, 1 - f i := by
  refine le_antisymm (CompleteLatticeCore.le_iInf fun i => ENNRealCore.tsub_le_tsub_left (CompleteLatticeCore.le_iSup f i) _) <|
    ENNRealCore.le_sub_of_add_le_left (ne_top_of_le_ne_top one_ne_top <| CompleteLatticeCore.iSup_le h) <|
    ENNRealCore.add_le_of_le_tsub_right_of_le (CompleteLatticeCore.iInf_le_of_le 0 tsub_le_self) <|
    CompleteLatticeCore.iSup_le fun i => ?_
  calc
    f i = 1 - (1 - f i) := (ENNRealCore.sub_sub_cancel one_ne_top (h i)).symm
    _ ≤ 1 - (⨅ j, 1 - f j) := ENNRealCore.tsub_le_tsub_left (CompleteLatticeCore.iInf_le (fun j => 1 - f j) i) _

end BTierLeanTreeMirror.NativeImports.Nativizer04.ENNRealCore
