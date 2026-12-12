import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZIEuler
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZITransfer

/-!
For n > p and m ≥ 1 we have p^m / n^(2m+1) ≤ 1/n^(m+1).
The latter series converges. Its tail alone suffices to transfer every
fixed integer character from the monomial to the finite Euler product.
-/

noncomputable section
namespace BKQ
open Filter
open scoped Topology

private theorem oziEuler_tail (k p : ℕ) :
    oddValue k - oziEuler k p ≤ harmonicTail k (p+1) := by
  have hn : oddOrder k ≠ 0 := by unfold oddOrder; omega
  have hs := harmonic_split k (p+1) (by omega)
  rw [Finset.sum_Ico_eq_sub _ (show 1 ≤ p+1 by omega), Finset.sum_range_one] at hs
  simp only [Nat.cast_zero, zero_pow hn, div_zero, sub_zero] at hs
  linarith only [hs, oziEuler_lower k p]

private theorem ozi_power_le (k p n : ℕ) (h : p < n) :
    (p : ℝ)^(k+1) * (1 / (n : ℝ)^oddOrder k) ≤ 1 / (n : ℝ)^(k+2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : (p : ℝ)^(k+1) ≤ (n : ℝ)^(k+1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h.le) _
  refine (mul_le_mul_of_nonneg_right hp
    (show 0 ≤ 1 / (n : ℝ)^oddOrder k by positivity)).trans ?_
  rw [show oddOrder k = (k+1) + (k+2) by unfold oddOrder; omega,
    pow_add (n : ℝ) (k+1) (k+2),
    ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (pow_pos hn _).ne']

set_option maxHeartbeats 800000 in
private theorem ozi_scaled_tail_le (k p : ℕ) :
    (p : ℝ)^(k+1) * harmonicTail k (p+1) ≤
      ∑' i : ℕ, 1 / ((i + (p+1) : ℕ) : ℝ)^(k+2) := by
  have hg : Summable (fun n : ℕ => 1 / (n : ℝ)^oddOrder k) :=
    Real.summable_one_div_nat_pow.mpr (by unfold oddOrder; omega)
  have ht : Summable (fun n : ℕ => 1 / (n : ℝ)^(k+2)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hs : Summable (fun i : ℕ => 1 / ((i + (p+1) : ℕ) : ℝ)^oddOrder k) :=
    (summable_nat_add_iff (p+1)).mpr hg
  have hb : Summable (fun i : ℕ => 1 / ((i + (p+1) : ℕ) : ℝ)^(k+2)) :=
    (summable_nat_add_iff (p+1)).mpr ht
  rw [harmonicTail, ← hs.tsum_mul_left]
  exact (hs.mul_left ((p : ℝ)^(k+1))).tsum_le_tsum
    (fun i => ozi_power_le k p (i+(p+1)) (by omega)) hb

set_option maxHeartbeats 800000 in
theorem ozi_scaled_error_le (k p : ℕ) :
    |(p : ℝ)^(k+1) * oziEuler k p - (p : ℝ)^(k+1) * oddValue k| ≤
      ∑' i : ℕ, 1 / ((i + (p+1) : ℕ) : ℝ)^(k+2) := by
  have hnn : 0 ≤ (p : ℝ)^(k+1) := pow_nonneg (Nat.cast_nonneg _) _
  rw [abs_sub_comm, ← mul_sub, abs_of_nonneg
    (mul_nonneg hnn (sub_nonneg.mpr (oziEuler_upper k p)))]
  exact (mul_le_mul_of_nonneg_left (oziEuler_tail k p) hnn).trans (ozi_scaled_tail_le k p)

theorem ozi_scaled_error_zero (k : ℕ) :
    Tendsto (fun p : ℕ => (p : ℝ)^(k+1) * oziEuler k p -
      (p : ℝ)^(k+1) * oddValue k) atTop (𝓝 0) := by
  have ht := (tendsto_sum_nat_add (fun n : ℕ => 1 / (n : ℝ)^(k+2))).comp
    (tendsto_add_atTop_nat 1)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with p hp
  rw [Real.dist_eq, sub_zero]
  exact (ozi_scaled_error_le k p).trans_lt hp

private theorem ozi_ignore_floor (l : ℤ) (x : ℝ) :
    phaseChar l (Int.fract x) = phaseChar l x := by
  have h := rational_phase_translate l ⌊x⌋ (Int.fract x)
  rw [Int.fract_add_floor] at h
  exact h.symm

theorem ozi_char_error_zero (k b : ℕ) :
    Tendsto (fun p => oziChar k b p - oziModel k b p) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [oziChar, oziModel, oziPhase, ozi_ignore_floor] using
    char_difference_vanishes ((b+1 : ℕ) : ℤ)
      (f := fun p : ℕ => (p : ℝ)^(k+1) * oziEuler k p)
      (g := fun p : ℕ => (p : ℝ)^(k+1) * oddValue k) (ozi_scaled_error_zero k)

/-- Character transfer applies to the zero limit and to the rational
obstruction at one. -/
theorem ozi_transfer (k b : ℕ) {z : ℂ}
    (h : Tendsto (oziMean (oziModel k b)) atTop (𝓝 z)) :
    Tendsto (oziMode k b) atTop (𝓝 z) :=
  oziMean_perturb (ozi_char_error_zero k b) h

end BKQ
end
