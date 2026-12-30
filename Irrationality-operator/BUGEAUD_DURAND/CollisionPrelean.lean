import BUGEAUD_DURAND.SeedRecurrencePrelean
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Finite collision-to-bad-prefix argument. Source-only prelean.
This receiver uses second moments; it does not assert the missing weighted
arithmetic collision estimate. -/

namespace BugeaudDurand.Collision

open scoped BigOperators ENNReal
open Set MeasureTheory Filter
open BugeaudDurand.Prefix BugeaudDurand.Flow

/-- Finite Markov estimate in real weights, applied to cylinder masses. -/
theorem BD_bad_prefix_mass {ι : Type*} (A : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i) (ε : ℝ) (hε : 0 < ε) :
    (∑ i ∈ A.filter (fun i => ε < p i), p i) ≤
      (∑ i ∈ A, p i ^ 2) / ε := by
  classical
  calc
    _ ≤ ∑ i ∈ A.filter (fun i => ε < p i), p i ^ 2 / ε := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := Finset.mem_filter.mp hi
      apply (le_div_iff₀ hε).2
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hh.2.le (hp i hh.1)
    _ = (∑ i ∈ A.filter (fun i => ε < p i), p i ^ 2) / ε := by
      rw [Finset.sum_div]
    _ ≤ (∑ i ∈ A, p i ^ 2) / ε := by
      apply div_le_div_of_nonneg_right _ hε.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi hnot => sq_nonneg _)

/-- Finite union of large-mass prefixes is controlled by its collision
energy. No independence of prefix events is required. -/
theorem BD_bad_prefix_measure {ι X : Type*} [MeasurableSpace X]
    (ν : Measure X) (A : Finset ι) (C : ι → Set X) (p : ι → ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i)
    (hmass : ∀ i ∈ A, ν (C i) = ENNReal.ofReal (p i))
    (ε : ℝ) (hε : 0 < ε) :
    ν (⋃ i ∈ A.filter (fun i => ε < p i), C i) ≤
      ENNReal.ofReal ((∑ i ∈ A, p i ^ 2) / ε) := by
  classical
  let D := A.filter (fun i => ε < p i)
  calc
    _ ≤ ∑ i ∈ D, ν (C i) := measure_biUnion_finset_le D _
    _ = ∑ i ∈ D, ENNReal.ofReal (p i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hmass i (Finset.mem_filter.mp hi).1
    _ = ENNReal.ofReal (∑ i ∈ D, p i) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro i hi
      exact hp i (Finset.mem_filter.mp hi).1
    _ ≤ _ := ENNReal.ofReal_le_ofReal (BD_bad_prefix_mass A p hp ε hε)

/-- The bad-prefix exceptional set is null when its arithmetic energy
majorant is summable. This uses the already precompiled native first
Borel-Cantelli lemma. -/
theorem BD_bad_prefix_limsup_null {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (bad : ℕ → Set X) (bound : ℕ → ENNReal)
    (hbad : ∀ n, ν (bad n) ≤ bound n)
    (hsum : (∑' n, bound n) ≠ ⊤) :
    ν (Filter.limsup bad atTop) = 0 := by
  apply MeasureTheory.measure_limsup_atTop_eq_zero
  exact ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hbad)

#print axioms BD_bad_prefix_mass
#print axioms BD_bad_prefix_measure
#print axioms BD_bad_prefix_limsup_null

end BugeaudDurand.Collision
