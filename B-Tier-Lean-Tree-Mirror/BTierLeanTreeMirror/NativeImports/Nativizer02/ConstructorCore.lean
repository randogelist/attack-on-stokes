/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the accompanying LICENSE.
Upstream authors: Johannes Hölzl, Mario Carneiro.
Modified for attack-on-stokes, Nativizer 02, batch N02.5.
Pinned Mathlib4: db584cd6d46c92f209a44c0f1c829460d327499d.
Sources: MeasureTheory/OuterMeasure/OfFunction.lean and
MeasureTheory/OuterMeasure/Induced.lean.

Local copies of the defining extension, countable-cover outer-measure,
induced-measure and trim constructions. The carrier is still the canonical
Mathlib OuterMeasure. Compatibility statements are explicit; the local
constructors use the same value functions, with proof irrelevance for the
structure proof fields. PREPARED_UNCOMPILED.
-/
import BTierLeanTreeMirror.NativeImports.Nativizer02.CountableCore

open Set Function Filter MeasureTheory OuterMeasure ENNReal
open scoped NNReal ENNReal Topology Function BigOperators

noncomputable section
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.ConstructorCore

section Extension

variable {α : Type*} {P : α → Prop}

/-- Pinned MeasureTheory.extend: the mass is infinite off the defining class. -/
def massExtend (m : ∀ s : α, P s → ℝ≥0∞) (s : α) : ℝ≥0∞ :=
  ⨅ h : P s, m s h

theorem massExtend_eq (m : ∀ s : α, P s → ℝ≥0∞) {s : α} (h : P s) :
    massExtend m s = m s h := by simp [massExtend, h]

theorem massExtend_eq_mathlib (m : ∀ s : α, P s → ℝ≥0∞) :
    massExtend m = MeasureTheory.extend m :=
  rfl

end Extension

section Outer

variable {α : Type*}

/-- Pinned OuterMeasure.ofFunction with its actual countable-cover
infimum and all three structure-field proofs. -/
def ofFunctionNative (m : Set α → ℝ≥0∞) (m_empty : m ∅ = 0) : OuterMeasure α :=
  let μ s := ⨅ (f : ℕ → Set α) (_ : s ⊆ ⋃ i, f i), ∑' i, m (f i)
  { measureOf := μ
    empty := by
      rw [← nonpos_iff_eq_zero]
      exact (iInf_le_of_le fun _ => ∅) <| iInf_le_of_le (empty_subset _) <| by simpa
    mono := fun {_ _} hs => iInf_mono fun _ => iInf_mono' fun hb => ⟨hs.trans hb, le_rfl⟩
    iUnion_nat := fun s _ =>
      ENNReal.le_of_forall_pos_le_add <| by
        intro ε hε (hb : (∑' i, μ (s i)) < ∞)
        rcases SeriesCore.exists_pos_sum_of_countable (ENNReal.coe_pos.2 hε).ne' ℕ with ⟨ε', hε', hl⟩
        grw [← hl]
        rw [← SeriesCore.tsum_add]
        choose f hf using
          show ∀ i, ∃ f : ℕ → Set α, (s i ⊆ ⋃ i, f i) ∧ (∑' i, m (f i)) < μ (s i) + ε' i by
            intro i
            have : μ (s i) < μ (s i) + ε' i :=
              ENNReal.lt_add_right (ne_top_of_le_ne_top hb.ne <| SeriesCore.le_tsum _)
                (by simpa using (hε' i).ne')
            rcases iInf_lt_iff.mp this with ⟨t, ht⟩
            exists t
            contrapose! ht
            exact le_iInf ht
        refine le_trans ?_ (SeriesCore.tsum_le_tsum fun i => le_of_lt (hf i).2)
        rw [← SeriesCore.tsum_prod, ← Nat.pairEquiv.symm.tsum_eq]
        refine iInf_le_of_le _ (iInf_le _ ?_)
        apply iUnion_subset
        intro i
        apply Subset.trans (hf i).1
        apply iUnion_subset
        simp only [Nat.pairEquiv_symm_apply]
        rw [iUnion_unpair]
        intro j
        apply subset_iUnion₂ i }

/-- Compatibility is definitional: the two constructors have the same
value function and all remaining fields are proofs. -/
theorem ofFunctionNative_eq_mathlib (m : Set α → ℝ≥0∞) (m_empty : m ∅ = 0) :
    ofFunctionNative m m_empty = OuterMeasure.ofFunction m m_empty :=
  rfl

theorem ofFunctionNative_apply (m : Set α → ℝ≥0∞) (m_empty : m ∅ = 0) (s : Set α) :
    ofFunctionNative m m_empty s =
      ⨅ (t : ℕ → Set α) (_ : s ⊆ ⋃ j, t j), ∑' n, m (t n) :=
  rfl

/-- Pinned inducedOuterMeasure, with the local extension and constructor. -/
def inducedNative {P : Set α → Prop} (m : ∀ s : Set α, P s → ℝ≥0∞)
    (P0 : P ∅) (m0 : m ∅ P0 = 0) : OuterMeasure α :=
  ofFunctionNative (massExtend m) ((massExtend_eq m P0).trans m0)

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
