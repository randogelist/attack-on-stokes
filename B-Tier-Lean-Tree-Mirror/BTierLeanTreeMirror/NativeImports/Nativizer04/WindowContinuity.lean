/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro
-/

/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Yury Kudryashov
-/

/-
Modified for attack-on-stokes, Nativizer 04, batch N04.3.
Upstream Mathlib revision db584cd6d46c92f209a44c0f1c829460d327499d.
Sources: Mathlib/MeasureTheory/Measure/MeasureSpace.lean
(Directed.measure_iUnion, Monotone.measure_iUnion,
Directed.measure_iInter, Antitone.measure_iInter, measure_biUnion_finset)
and Mathlib/Data/ENNReal/Operations.lean (ENNReal.sub_iSup).

Specialize the continuity theorems to Nat-indexed measurable families
and probability measures. The upstream disjointification/finite-sum proof
is specialized to the existing Nativizer02 first-occurrence core and
countable additivity. Continuity from above uses the probability complement
identity and the bounded branch of the pinned ENNReal subtraction proof.
The canonical Measure, Set, MeasurableSpace and ENNReal foundations remain
shared. No use of the upstream general measure-continuity theorems.
Prepared source only; not compiler verified.
-/

import BTierLeanTreeMirror.NativeImports.Nativizer02.ProbabilityMass
import BTierLeanTreeMirror.NativeImports.Nativizer02.CountableCore
import BTierLeanTreeMirror.NativeImports.Nativizer04.CompleteLatticeCore

open Set Function MeasureTheory Measure ENNReal
open scoped ENNReal BigOperators

noncomputable section
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer04.WindowContinuity

universe u

variable {α : Type u} [MeasurableSpace α] {μ : Measure α}

/-- The native first-occurrence pieces of a measurable sequence are measurable. -/
theorem measurable_disjointedNat {s : ℕ → Set α}
    (hm : ∀ n, MeasurableSet (s n)) (n : ℕ) :
    MeasurableSet (Nativizer02.CountableCore.disjointedNat s n) := by
  have heq : Nativizer02.CountableCore.disjointedNat s n =
      s n \ (⋃ j : {j : ℕ // j < n}, s j.val) := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      intro hx'
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
      exact hx.2 j.val j.property hj
    · rintro ⟨hx, hnot⟩
      refine ⟨hx, ?_⟩
      intro j hj h
      exact hnot (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, h⟩)
  rw [heq]
  exact (hm n).diff (MeasurableSet.iUnion fun j => hm j.val)

/-- Finite disjoint additivity, specialized from the pinned finite-union proof.
The countable additivity step is supplied by the existing Nativizer02 core. -/
theorem measure_biUnion_finset {I : Finset ℕ} {f : ℕ → Set α}
    (hd : Pairwise (Disjoint on f)) (hm : ∀ i, MeasurableSet (f i)) :
    μ (⋃ i ∈ I, f i) = ∑ i ∈ I, μ (f i) := by
  rw [← Finset.sum_attach, Finset.attach_eq_univ, ← tsum_fintype (L := .unconditional I)]
  rw [biUnion_eq_iUnion]
  apply Nativizer02.MeasureFoundation.measure_iUnion
  · intro i j hij
    exact hd (fun h => hij (Subtype.ext h))
  · intro i
    exact hm i.val

/-- Continuity from below for the measurable Nat-indexed family used in MMSM.
The finite-sum estimate is the Nat-specialized directed-union argument. -/
theorem measure_iUnion_nat {s : ℕ → Set α}
    (hs : Monotone s) (hm : ∀ n, MeasurableSet (s n)) :
    μ (⋃ n, s n) = ⨆ n, μ (s n) := by
  classical
  set Sd : ℕ → Set α := Nativizer02.CountableCore.disjointedNat s
  have hSd : ∀ n, MeasurableSet (Sd n) := measurable_disjointedNat hm
  have hdis : Pairwise (Disjoint on Sd) :=
    Nativizer02.CountableCore.disjoint_disjointedNat s
  refine le_antisymm ?_ (CompleteLatticeCore.iSup_le fun i =>
    Nativizer02.MeasureFoundation.measure_mono (subset_iUnion s i))
  calc
    μ (⋃ n, s n) = μ (⋃ n, Sd n) := by
      rw [show (⋃ n, Sd n) = ⋃ n, s n from Nativizer02.CountableCore.iUnion_disjointedNat s]
    _ = ∑' n, μ (Sd n) := Nativizer02.MeasureFoundation.measure_iUnion hdis hSd
    _ = ⨆ I : Finset ℕ, ∑ n ∈ I, μ (Sd n) := ENNReal.tsum_eq_iSup_sum
    _ ≤ ⨆ n, μ (s n) := CompleteLatticeCore.iSup_le fun I => by
      let N : ℕ := I.sup id
      have hN (n : ℕ) (hn : n ∈ I) : n ≤ N := Finset.le_sup (f := id) hn
      calc
        (∑ n ∈ I, μ (Sd n)) = μ (⋃ n ∈ I, Sd n) :=
          (measure_biUnion_finset (μ := μ) (I := I) hdis hSd).symm
        _ ≤ μ (s N) := Nativizer02.MeasureFoundation.measure_mono
          (iUnion₂_subset fun n hn =>
            (Nativizer02.CountableCore.disjointedNat_subset s n).trans (hs (hN n hn)))
        _ ≤ ⨆ n, μ (s n) := CompleteLatticeCore.le_iSup (fun n => μ (s n)) N

/-- The bounded branch of the pinned ENNReal.sub_iSup proof at a = 1. -/
theorem one_sub_iSup {f : ℕ → ℝ≥0∞} (h : ∀ i, f i ≤ 1) :
    (1 - ⨆ i, f i) = ⨅ i, 1 - f i := by
  refine le_antisymm (CompleteLatticeCore.le_iInf fun i => tsub_le_tsub_left (CompleteLatticeCore.le_iSup f i) _) <|
    ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top one_ne_top <| CompleteLatticeCore.iSup_le h) <|
    add_le_of_le_tsub_right_of_le (CompleteLatticeCore.iInf_le_of_le 0 tsub_le_self) <|
    CompleteLatticeCore.iSup_le fun i => ?_
  calc
    f i = 1 - (1 - f i) := (ENNReal.sub_sub_cancel one_ne_top (h i)).symm
    _ ≤ 1 - (⨅ j, 1 - f j) := tsub_le_tsub_left (CompleteLatticeCore.iInf_le (fun j => 1 - f j) i) _

/-- The probability complement formula in the direction needed below. -/
theorem mass_eq_one_sub_compl [IsProbabilityMeasure μ] (t : Set α)
    (ht : MeasurableSet t) : μ t = 1 - μ (tᶜ) := by
  simpa only [compl_compl] using
    (Nativizer02.ProbabilityMass.prob_compl_eq_one_sub₀
      (μ := μ) (s := tᶜ) ht.compl.nullMeasurableSet)

/-- Continuity from above for measurable decreasing natural-number windows
under the one fixed probability law. -/
theorem measure_iInter_nat [IsProbabilityMeasure μ] {s : ℕ → Set α}
    (hs : Antitone s) (hm : ∀ n, MeasurableSet (s n)) :
    μ (⋂ n, s n) = ⨅ n, μ (s n) := by
  have hc : Monotone (fun n => (s n)ᶜ) := by
    intro i j hij x hx hxsj
    exact hx (hs hij hxsj)
  have hbound : ∀ n, μ ((s n)ᶜ) ≤ 1 :=
    fun n => Nativizer02.ProbabilityMass.prob_le_one (μ := μ) (s := (s n)ᶜ)
  calc
    μ (⋂ n, s n) = 1 - μ (⋃ n, (s n)ᶜ) := by
      rw [← Set.compl_iInter]
      exact mass_eq_one_sub_compl (μ := μ) _ (MeasurableSet.iInter hm)
    _ = 1 - (⨆ n, μ ((s n)ᶜ)) := by
      rw [measure_iUnion_nat (μ := μ) hc (fun n => (hm n).compl)]
    _ = ⨅ n, 1 - μ ((s n)ᶜ) := one_sub_iSup hbound
    _ = ⨅ n, μ (s n) := CompleteLatticeCore.iInf_congr fun n =>
      (mass_eq_one_sub_compl (μ := μ) (s n) (hm n)).symm

end BTierLeanTreeMirror.NativeImports.Nativizer04.WindowContinuity
