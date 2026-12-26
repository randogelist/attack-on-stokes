import Spine.IntervalTrace
import Spine.TailParity

/-! A deficit for even coefficients on the equal end intervals. -/

namespace SteklovOdd

noncomputable def tailShift (v : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  intervalShift (evenPart v N) N 0 (Real.pi * t)

theorem halfSeries_tail_deficit (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    tailMass t (fun x => halfSeries v N x - tailShift v N t) +
      (2 * oddCosRecip t - t) * halfCost (evenPart v N) N ≤ oddCosRecip t * halfCost v N := by
  have hp := mul_pos Real.pi_pos ht.1
  have hb : Real.pi * t ≤ Real.pi := mul_le_of_le_one_right Real.pi_pos.le ht.2.le
  have he := halfSeries_interval (evenPart v N) N le_rfl hp hb
  rw [sub_zero, mul_comm Real.pi t, mul_div_cancel_right₀ _ Real.pi_pos.ne',
    mul_comm t Real.pi] at he
  rw [halfSeries_tail_identity, halfCost_split v N, tailShift]
  linarith only [he, oddWave_tail (oddPart v N) N ht]

theorem halfSeries_tail_strict (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (he : 0 < halfCost (evenPart v N) N) :
    tailMass t (fun x => halfSeries v N x - tailShift v N t) < oddCosRecip t * halfCost v N := by
  have hp : 0 < 2 * oddCosRecip t - t := by linarith only [lt_oddCosRecip ht, ht.1]
  exact (lt_add_of_pos_right _ (mul_pos hp he)).trans_le (halfSeries_tail_deficit v N ht)

theorem halfSeries_tail (v : ℕ → ℝ) (N : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    tailMass t (fun x => halfSeries v N x - tailShift v N t) ≤ oddCosRecip t * halfCost v N := by
  have hp : 0 < 2 * oddCosRecip t - t := by linarith only [lt_oddCosRecip ht, ht.1]
  exact (le_add_of_nonneg_right (mul_nonneg hp.le
    (halfCost_nonneg (evenPart v N) N))).trans (halfSeries_tail_deficit v N ht)

end SteklovOdd
