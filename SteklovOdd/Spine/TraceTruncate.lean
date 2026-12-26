import Spine.BlockOrthogonal
import Spine.ExcessSplit
import Spine.IntervalTrace

/-! A finite dimension at prescribed relative accuracy. All frequencies
above the cutoff are handled by the orthogonality identity. -/

namespace SteklovOdd

theorem excess_truncate (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) {t d q A s : ℝ}
    (hs : 0 < s) (ha : 0 < A)
    (h : excessCost (halfSeries v M) t d q ≤ A * halfCost v M)
    (hcut : 1 ≤ A*s*((M+1 : ℕ) : ℝ)) :
    excessCost (halfSeries v N) t d ((1+s)*q) ≤ (1+s)*A * halfCost v N := by
  let w := afterModes v M
  have hn : 0 ≤ halfNormSq w N :=
    mul_nonneg Real.pi_div_two_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : halfNormSq w N ≤ A*s * halfCost w N := by
    refine (le_mul_of_one_le_left hn hcut).trans ?_
    rw [mul_assoc (A*s)]
    exact mul_le_mul_of_nonneg_left (halfNormSq_after v M N) (mul_pos ha hs).le
  have hf : 0 < 1+s := add_pos one_pos hs
  have hg : 0 < 1+1/s := add_pos one_pos (one_div_pos.mpr hs)
  have hh : halfSeries v N = fun x => halfSeries v M x + halfSeries w N x :=
    funext (halfSeries_blocks v hm)
  rw [hh, halfCost_blocks v hm, mul_add ((1+s)*A)]
  refine (excessCost_add_le (continuous_halfSeries v M)
    (continuous_halfSeries w N) t d q hs).trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hf.le
  · rw [halfSeries_sq]
    refine (mul_le_mul_of_nonneg_left he hg.le).trans_eq ?_
    have hi : (1+1/s)*s = 1+s := by rw [add_mul, one_mul, div_mul_cancel₀ _ hs.ne', add_comm]
    change (1+1/s) * (A*s * halfCost w N) = (1+s)*A * halfCost w N
    calc
      _ = ((1+1/s)*s) * A * halfCost w N := by ring
      _ = _ := by rw [hi]

theorem halfSeries_tail_tolerance (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N)
    {t d q δ : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hd : 0 < δ)
    (h : excessCost (halfSeries v M) t d q ≤ (oddCosRecip t + δ) * halfCost v M)
    (hcut : 1 ≤ δ * ((M+1 : ℕ) : ℝ)) :
    ∃ r : ℝ, (0 ≤ q → 0 ≤ r) ∧
      excessCost (halfSeries v N) t d r ≤ (oddCosRecip t + 2*δ) * halfCost v N := by
  let A := oddCosRecip t + δ
  have ha : 0 < A := add_pos (oddCosRecip_bounds ht).1 hd
  have hs := div_pos hd ha
  have he : A*(δ/A) = δ := mul_div_cancel₀ _ ha.ne'
  have hc : 1 ≤ A*(δ/A)*((M+1 : ℕ) : ℝ) := by rw [he]; exact hcut
  have hA : (1+δ/A)*A = oddCosRecip t + 2*δ := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ ha.ne']
    unfold A
    ring
  refine ⟨(1+δ/A)*q, fun hq => mul_nonneg (add_pos one_pos hs).le hq, ?_⟩
  rw [← hA]
  exact excess_truncate v hm hs ha h hc

end SteklovOdd
