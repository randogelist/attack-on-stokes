import Spine.HalfScreen
import Spine.FiniteExcess
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A uniform bound for the envelope threshold in terms of the number
of cosine coefficients and their weighted energy. -/

namespace SteklovOdd

theorem halfEnvelope_sq_le (v : ℕ → ℝ) (N : ℕ) :
    halfEnvelope v N ^ 2 * (Real.pi / 2) ≤ (N : ℝ) * halfCost v N := by
  have hc : halfEnvelope v N ^ 2 ≤ (N : ℝ) * ∑ i ∈ Finset.range N, (v i) ^ 2 := by
    simpa [halfEnvelope, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1 : ℝ)) (fun i => |v i|)
  have hw : (∑ i ∈ Finset.range N, (v i) ^ 2) ≤
      ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * (v i) ^ 2 := by
    refine Finset.sum_le_sum ?_
    intro i _
    exact le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr (Nat.succ_pos i))
  refine (mul_le_mul_of_nonneg_right hc Real.pi_div_two_pos.le).trans ?_
  rw [halfCost, mul_assoc (N : ℝ), mul_comm _ (Real.pi / 2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw Real.pi_div_two_pos.le)
    (Nat.cast_nonneg N)

theorem envelope_excess {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (v : ℕ → ℝ) (N : ℕ)
    (h : 2 * (N : ℝ) * t ≤ oddCosRecip t) :
    excessCost (halfSeries v N) t 0 (halfEnvelope v N ^ 2) ≤
      oddCosRecip t * halfCost v N := by
  rw [excess_envelope]
  have he := mul_le_mul_of_nonneg_right (halfEnvelope_sq_le v N) ht.1.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (halfCost_nonneg v N))
  linarith only [he]

end SteklovOdd
