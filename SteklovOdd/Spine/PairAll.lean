import Spine.PairRegions
import Spine.PairSmall
import Spine.PairMiddle
import Spine.PairLarge
import Spine.SeriesScale
import Spine.FiniteExcess

/-! A certificate for every real combination of the first and second
cosine, without a monotonicity or coefficient hypothesis. -/

namespace SteklovOdd

open Set

theorem pair_unit_excess {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    ∃ d q : ℝ, 0 ≤ q ∧
      excessCost (pairWave 1 b) t d q ≤ oddCosRecip t * (Real.pi / 2 * (1 + 2*b^2)) := by
  rcases le_total t (1/3) with hl | hl
  · exact pair_small t b (pair_small_rate ht hl)
  rcases le_total t (3/5) with hu | hu
  · obtain ⟨ha,hb⟩ := pair_middle_rate hl hu
    exact ⟨0, 1/2, by norm_num, pair_middle t b ha hb⟩
  obtain ⟨q,hq,h⟩ := pair_large ht hu (pair_large_rate ht hu) b
  exact ⟨0, q, hq, h⟩

theorem pair_excess_all {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) :
    ∃ d q : ℝ, 0 ≤ q ∧ excessCost (halfSeries v 2) t d q ≤ oddCosRecip t * halfCost v 2 := by
  have hw : halfSeries v 2 = pairWave (v 0) (v 1) := by
    funext x
    rw [halfSeries, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num [pairWave]
  have hc : halfCost v 2 = Real.pi / 2 * ((v 0)^2 + 2*(v 1)^2) := by
    rw [halfCost, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    norm_num
  by_cases hv : v 0 = 0
  · refine ⟨0, halfEnvelope v 2 ^ 2, sq_nonneg _, ?_⟩
    rw [excess_envelope, hc, halfEnvelope, Finset.sum_range_succ _ 1, Finset.sum_range_one]
    simp only [hv, abs_zero, zero_add, sq_abs, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_right (lt_oddCosRecip ht).le
      (mul_nonneg Real.pi_pos.le (sq_nonneg (v 1)))]
  let b := v 1 / v 0
  have he : v 0 * b = v 1 := mul_div_cancel₀ _ hv
  obtain ⟨d,q,hq,h⟩ := pair_unit_excess ht b
  have hs : halfSeries v 2 = fun x => v 0 * pairWave 1 b x := by
    funext x
    rw [hw, pairWave, pairWave, mul_add, one_mul, ← mul_assoc (v 0) b, he]
  have hE : halfCost v 2 = (v 0)^2 * (Real.pi / 2 * (1 + 2*b^2)) := by
    rw [hc, ← he]
    ring
  refine ⟨v 0 * d, (v 0)^2 * q, mul_nonneg (sq_nonneg _) hq, ?_⟩
  rw [hs, excessCost_scale, hE, mul_left_comm (oddCosRecip t)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem finiteExcess_two {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ (d q : ℚ) (n M : ℕ) (b : Fin M → ℚ), 0 ≤ q ∧ 0 < n ∧
      0 < matrixEnergy (fun i => (b i : ℝ)) ∧
      sampledExcess v 2 t d q n <
        matrixRatio t (fun i => (b i : ℝ)) * halfCost v 2 + ε := by
  obtain ⟨d,q,hq,he⟩ := pair_excess_all ht v
  exact exists_finite_excess ht v 2 (excess_approx v 2 hq he) ε hε

theorem HalfWeight.pair_mass {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {w : ℝ → ℝ} (hw : HalfWeight w t) (v : ℕ → ℝ) :
    centerMass w t 2 v ≤ oddCosRecip t * halfCost v 2 := by
  obtain ⟨d,q,hq,he⟩ := pair_excess_all ht v
  exact (hw.center_le_excess ht.1 (continuous_halfSeries v 2) le_rfl d hq).trans he

end SteklovOdd
