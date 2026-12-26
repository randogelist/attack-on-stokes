import Spine.IntervalWeights
import Spine.TailBound

/-! Two families of densities for which the finite-vector estimate
holds without restrictions on the coefficients. -/

namespace SteklovOdd

open Set

theorem halfEstimate_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
    HalfEstimate (intervalWeight a b) ((b - a) / Real.pi) := by
  have ht : (b - a) / Real.pi ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hab) Real.pi_pos,
      (div_le_one Real.pi_pos).mpr ((sub_le_self _ ha).trans hb)⟩
  have hf : (b-a)/Real.pi ≤ oddCosRecip ((b-a)/Real.pi) := by
    rcases ht.2.lt_or_eq with h | h
    · exact (lt_oddCosRecip ⟨ht.1, h⟩).le
    · rw [h, oddCosRecip_one]
  intro v N
  refine ⟨intervalShift v N a b, ?_⟩
  rw [intervalWeight_mass ha hab hb]
  exact (halfSeries_interval v N ha hab hb).trans
    (mul_le_mul_of_nonneg_right hf (halfCost_nonneg v N))

theorem halfEstimate_tails {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HalfEstimate (tailWeight t) t := by
  intro v N
  refine ⟨tailShift v N t, ?_⟩
  rw [tailWeight_mass ht (f := fun x => halfSeries v N x - tailShift v N t)
    ((continuous_halfSeries v N).sub continuous_const)]
  exact halfSeries_tail v N ht

end SteklovOdd
