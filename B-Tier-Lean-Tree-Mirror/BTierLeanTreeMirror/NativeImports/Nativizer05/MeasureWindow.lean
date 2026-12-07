/-
Adapted from Mathlib at db584cd6d46c92f209a44c0f1c829460d327499d:
* Mathlib/MeasureTheory/Measure/MeasureSpace.lean
  Copyright (c) 2017 Johannes Hölzl.
  Authors: Johannes Hölzl, Mario Carneiro.
* Mathlib/MeasureTheory/OuterMeasure/Basic.lean
  Copyright (c) 2017 Johannes Hölzl. All rights reserved.
  Authors: Johannes Hölzl, Mario Carneiro
Released under Apache 2.0 as described in the accompanying LICENSE.

Changes: specialize the pinned directed-union and directed-intersection
proofs to Nat, removing the generic countability/cofinal-sequence reductions;
use the local Nat union proof in the intersection proof; derive null-union
closure directly from Nativizer02's extracted countable subadditivity.
Canonical Mathlib measure types and remaining lower-level lemmas are retained.
-/
import Mathlib.MeasureTheory.Measure.MeasureSpace
import BTierLeanTreeMirror.NativeImports.Nativizer02.MeasureFoundation

open Set Filter Function MeasureTheory Measure ENNReal
open scoped ENNReal BigOperators Topology

set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer05.MeasureWindow

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Nat specialization of the pinned Directed.measure_iUnion proof, retaining
the measurable-hull and finite-sum argument. -/
theorem measure_iUnion_directed_nat {t : Nat → Set α}
    (hd : Directed (· ⊆ ·) t) :
    μ (⋃ n, t n) = ⨆ n, μ (t n) := by
  -- The `≥` inequality is trivial
  refine le_antisymm ?_ (iSup_le fun i ↦ measure_mono <| subset_iUnion _ _)
  -- Choose `T n ⊇ t n` of the same measure, put `Td n = disjointed T`
  set T : ℕ → Set α := fun n => toMeasurable μ (t n)
  set Td : ℕ → Set α := disjointed T
  have hm : ∀ n, MeasurableSet (Td n) := .disjointed fun n ↦ measurableSet_toMeasurable _ _
  calc
    μ (⋃ n, t n) = μ (⋃ n, Td n) := by rw [iUnion_disjointed, measure_iUnion_toMeasurable]
    _ ≤ ∑' n, μ (Td n) := measure_iUnion_le _
    _ = ⨆ I : Finset ℕ, ∑ n ∈ I, μ (Td n) := ENNReal.tsum_eq_iSup_sum
    _ ≤ ⨆ n, μ (t n) := iSup_le fun I => by
      rcases hd.finset_le I with ⟨N, hN⟩
      calc
        (∑ n ∈ I, μ (Td n)) = μ (⋃ n ∈ I, Td n) :=
          (measure_biUnion_finset ((disjoint_disjointed T).set_pairwise I) fun n _ => hm n).symm
        _ ≤ μ (⋃ n ∈ I, T n) := measure_mono (iUnion₂_mono fun n _hn => disjointed_subset _ _)
        _ = μ (⋃ n ∈ I, t n) := measure_biUnion_toMeasurable I.countable_toSet _
        _ ≤ μ (t N) := measure_mono (iUnion₂_subset hN)
        _ ≤ ⨆ n, μ (t n) := le_iSup (μ ∘ t) N

/-- Nat specialization of continuity from below. -/
theorem measure_iUnion_monotone_nat {s : Nat → Set α}
    (hs : Monotone s) :
    μ (⋃ n, s n) = ⨆ n, μ (s n) :=
  measure_iUnion_directed_nat
    (fun i j => ⟨max i j, hs (le_max_left i j), hs (le_max_right i j)⟩)

/-- Convergence of monotone Nat-indexed masses using the local union
identity and local monotone-supremum convergence. No measurable-set
hypothesis is added. -/
theorem tendsto_measure_iUnion_nat {s : Nat → Set α} (hs : Monotone s) :
    Tendsto (fun n => μ (s n)) atTop (𝓝 (μ (⋃ n, s n))) := by
  rw [measure_iUnion_monotone_nat hs]
  exact Nativizer02.LimitCore.tendsto_atTop_iSup
    (fun _ _ h => Nativizer02.MeasureFoundation.measure_mono (hs h))

/-- Nat specialization of the pinned Directed.measure_iInter proof,
using the local union proof. -/
theorem measure_iInter_directed_nat {s : Nat → Set α}
    (h : ∀ i, NullMeasurableSet (s i) μ)
    (hd : Directed (· ⊇ ·) s) (hfin : ∃ i, μ (s i) ≠ ∞) :
    μ (⋂ i, s i) = ⨅ i, μ (s i) := by
  rcases hfin with ⟨k, hk⟩
  have : ∀ t ⊆ s k, μ t ≠ ∞ := fun t ht => ne_top_of_le_ne_top hk (measure_mono ht)
  rw [← ENNReal.sub_sub_cancel hk (iInf_le (fun i => μ (s i)) k), ENNReal.sub_iInf, ←
    ENNReal.sub_sub_cancel hk (measure_mono (iInter_subset _ k)), ←
    measure_sdiff (iInter_subset _ k) (.iInter h) (this _ (iInter_subset _ k)),
    sdiff_iInter, measure_iUnion_directed_nat]
  · congr 1
    refine le_antisymm (iSup_mono' fun i => ?_) (iSup_mono fun i => le_measure_sdiff)
    rcases hd i k with ⟨j, hji, hjk⟩
    use j
    rw [← measure_sdiff hjk (h _) (this _ hjk)]
    gcongr
  · exact hd.mono_comp _ fun _ _ => sdiff_subset_sdiff_right

/-- Nat specialization of continuity from above. -/
theorem measure_iInter_antitone_nat {s : Nat → Set α}
    (hs : Antitone s) (hsm : ∀ i, NullMeasurableSet (s i) μ)
    (hfin : ∃ i, μ (s i) ≠ ∞) :
    μ (⋂ i, s i) = ⨅ i, μ (s i) :=
  measure_iInter_directed_nat hsm
    (fun i j => ⟨max i j, hs (le_max_left i j), hs (le_max_right i j)⟩) hfin

/-- Countable null-union closure, specialized to Nat, from the extracted
outer-measure subadditivity proof. -/
theorem measure_iUnion_null_nat {s : Nat → Set α}
    (h : ∀ i, μ (s i) = 0) :
    μ (⋃ i, s i) = 0 := by
  exact (Nativizer02.OuterNullCore.outerMeasure_iUnion_null_iff μ.toOuterMeasure).2 h

end BTierLeanTreeMirror.NativeImports.Nativizer05.MeasureWindow
