/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the accompanying LICENSE.
Upstream authors: Johannes Hölzl, Mario Carneiro.
Modified for attack-on-stokes, Nativizer 02, batch N02.4.
Pinned Mathlib4: db584cd6d46c92f209a44c0f1c829460d327499d.
Sources: MeasureTheory/OuterMeasure/OfFunction.lean and
MeasureTheory/OuterMeasure/Induced.lean.

The copied comparison, extension and infimum proofs below now use the
project-owned constructors from batch N02.5. The canonical carrier remains.
PREPARED_UNCOMPILED.
-/
import BTierLeanTreeMirror.NativeImports.Nativizer02.OuterConstructorCore
import Mathlib.MeasureTheory.OuterMeasure.Operations

open Set Function Filter MeasureTheory OuterMeasure ENNReal
open scoped ENNReal Function BigOperators Topology

noncomputable section
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.InducedCore

section OfFunction

variable {α : Type*} {m : Set α → ℝ≥0∞} {m_empty : m ∅ = 0}

theorem ofFunction_le (s : Set α) : ConstructorCore.ofFunctionNative m m_empty s ≤ m s :=
  let f : ℕ → Set α := fun i => Nat.casesOn i s fun _ => ∅
  iInf_le_of_le f <|
    iInf_le_of_le (subset_iUnion f 0) <|
      le_of_eq <| tsum_eq_single 0 <| by
        rintro (_ | i)
        · simp
        · simp [f, m_empty]

theorem ofFunction_eq (s : Set α) (m_mono : ∀ ⦃t : Set α⦄, s ⊆ t → m s ≤ m t)
    (m_subadd : ∀ s : ℕ → Set α, m (⋃ i, s i) ≤ ∑' i, m (s i)) :
    ConstructorCore.ofFunctionNative m m_empty s = m s :=
  le_antisymm (ofFunction_le s) <|
    le_iInf fun f => le_iInf fun hf => le_trans (m_mono hf) (m_subadd f)

theorem le_ofFunction {μ : OuterMeasure α} :
    μ ≤ ConstructorCore.ofFunctionNative m m_empty ↔ ∀ s, μ s ≤ m s :=
  ⟨fun H s => le_trans (H s) (ofFunction_le s), fun H _ =>
    le_iInf fun f =>
      le_iInf fun hs =>
        le_trans (μ.mono hs) <| le_trans (CountableCore.outerMeasure_iUnion_le μ f) <| SeriesCore.tsum_le_tsum fun _ => H _⟩

end OfFunction

section Extend

variable {α : Type*} {P : α → Prop}
variable (m : ∀ s : α, P s → ℝ≥0∞)

theorem extend_eq {s : α} (h : P s) : ConstructorCore.massExtend m s = m s h := ConstructorCore.massExtend_eq m h

end Extend

section ExtendSet

variable {α : Type*} {P : Set α → Prop}
variable {m : ∀ s : Set α, P s → ℝ≥0∞}
variable {P0 : P ∅} {m0 : m ∅ P0 = 0}
variable (PU : ∀ ⦃f : ℕ → Set α⦄ (_hm : ∀ i, P (f i)), P (⋃ i, f i))
variable (msU : ∀ ⦃f : ℕ → Set α⦄ (hm : ∀ i, P (f i)), m (⋃ i, f i) (PU hm) ≤ ∑' i, m (f i) (hm i))
variable (m_mono : ∀ ⦃s₁ s₂ : Set α⦄ (hs₁ : P s₁) (hs₂ : P s₂), s₁ ⊆ s₂ → m s₁ hs₁ ≤ m s₂ hs₂)

include PU msU in
theorem extend_iUnion_le_tsum_nat' (s : ℕ → Set α) :
    ConstructorCore.massExtend m (⋃ i, s i) ≤ ∑' i, ConstructorCore.massExtend m (s i) := by
  by_cases! h : ∀ i, P (s i)
  · rw [extend_eq _ (PU h), congr_arg tsum _]
    · apply msU h
    funext i
    apply extend_eq _ (h i)
  · obtain ⟨i, hi⟩ := h
    exact le_trans (le_iInf fun h => hi.elim h) (SeriesCore.le_tsum i)

include m_mono in
theorem extend_mono' ⦃s₁ s₂ : Set α⦄ (h₁ : P s₁) (hs : s₁ ⊆ s₂) : ConstructorCore.massExtend m s₁ ≤ ConstructorCore.massExtend m s₂ := by
  refine le_iInf ?_
  intro h₂
  rw [extend_eq m h₁]
  exact m_mono h₁ h₂ hs

theorem le_inducedOuterMeasure {μ : OuterMeasure α} :
    μ ≤ ConstructorCore.inducedNative m P0 m0 ↔ ∀ (s) (hs : P s), μ s ≤ m s hs :=
  le_ofFunction.trans <| forall_congr' fun _s => le_iInf_iff

include PU msU m_mono

theorem inducedOuterMeasure_eq_extend' {s : Set α} (hs : P s) :
    ConstructorCore.inducedNative m P0 m0 s = ConstructorCore.massExtend m s :=
  ofFunction_eq s (fun _t => extend_mono' m_mono hs) (extend_iUnion_le_tsum_nat' PU msU)

theorem inducedOuterMeasure_eq' {s : Set α} (hs : P s) : ConstructorCore.inducedNative m P0 m0 s = m s hs :=
  (inducedOuterMeasure_eq_extend' PU msU m_mono hs).trans <| extend_eq _ _

theorem inducedOuterMeasure_eq_iInf (s : Set α) :
    ConstructorCore.inducedNative m P0 m0 s = ⨅ (t : Set α) (ht : P t) (_ : s ⊆ t), m t ht := by
  apply le_antisymm
  · simp only [le_iInf_iff]
    intro t ht hs
    exact ((ConstructorCore.inducedNative m P0 m0).mono hs).trans_eq
      (inducedOuterMeasure_eq' _ msU m_mono ht)
  · refine le_iInf ?_
    intro f
    refine le_iInf ?_
    intro hf
    refine le_trans ?_ (extend_iUnion_le_tsum_nat' _ msU _)
    refine le_iInf ?_
    intro h2f
    exact iInf_le_of_le _ (iInf_le_of_le h2f <| iInf_le _ hf)

end ExtendSet

end BTierLeanTreeMirror.NativeImports.Nativizer02.InducedCore
