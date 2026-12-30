import CollatzReciprocal20.HistogramBound.Spine.Joint
import CollatzPrefixCount.Spine.Dyadic
import CollatzDeltaOne.Spine.RawMix
import CollatzDeltaOne.Spine.Abel
import CollatzDeltaOne.Spine.Assemble

/-! The original precision at scale j+2 dominates the third power
at dyadic length 2^j. A finite initial sum absorbs all earlier scales. -/
namespace CollatzRS20
open Finset Filter Topology
open ConditionalClosure.Reciprocal20
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem HistogramBound.cubic (h : HistogramBound) : Periods.DyadicHistogram 3 := by
  obtain ⟨J,hJ⟩ := h
  let f (j : ℕ) := (2^j)^3 * Periods.discrepancy (2^j)
  let L := 1 + ∑ j ∈ range J, f j
  refine ⟨L, ?_⟩
  intro j
  by_cases hj : j < J
  · have hs : f j ≤ ∑ i ∈ range J, f i :=
      single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
    have hl : f j ≤ L := hs.trans (Nat.le_add_left _ _)
    have ht : 1 ≤ (2:ℕ)^(2^j) := Nat.succ_le_of_lt (by positivity)
    exact hl.trans ((Nat.mul_one L).symm.le.trans (Nat.mul_le_mul_left L ht))
  · have he : depth (j+2) = 2^j := by
      unfold depth
      rw [pow_add, show (2:ℕ)^2 = 4 by decide, Nat.mul_div_cancel _ (by decide : 0 < 4)]
    have hp : (2^j)^3 ≤ precision (j+2) := by
      unfold precision
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hh := hJ (j+2) (by omega)
    rw [he, discrepancy_eq_record] at hh
    have hl : 1 ≤ L := Nat.le_add_right _ _
    exact ((Nat.mul_le_mul_right _ hp).trans hh).trans
      ((Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ hl))

theorem HistogramBound.shell (h : HistogramBound) : CollatzDeltaOne.Inverse.ShellMix := by
  obtain ⟨D,hD,hm⟩ := integer_to_mix (Periods.integer_of_histogram h.cubic)
  exact CollatzDeltaOne.Inverse.shell_of_raw (CollatzDeltaOne.Inverse.raw_of_mix hD hm)

theorem HistogramBound.limit (h : HistogramBound) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨A,_,ha,hu,ht⟩ := CollatzDeltaOne.density_of_shell h.shell
  exact ⟨A / CollatzDeltaOne.drift, div_nonneg ha CollatzDeltaOne.drift_pos.le, hu, ht⟩

end CollatzRS20
