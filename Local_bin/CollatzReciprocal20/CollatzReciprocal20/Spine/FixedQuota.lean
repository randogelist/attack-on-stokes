import CollatzReciprocal20.Spine.IntegerScan
import CollatzReciprocal20.Spine.OneHit

/-! Only one pair of integer parameters is needed for each exponent.
All powers are kept symbolic until the specialized entry point. -/

namespace CollatzRS20
open Finset
open scoped Real
set_option maxHeartbeats 8000000

theorem scanTheta_le : scanTheta ≤ 99/100 := by
  have ht : (1:ℝ)/10 ≤ Real.sin (π/28) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube (show 0 ≤ π/28 by positivity))
    have hc : (π/28)^3 ≤ (1/7:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _
    linarith [Real.pi_gt_three]
  unfold scanTheta
  rw [show π/14 = 2*(π/28) by ring, Real.cos_two_mul_eq_one_sub]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10) ht 2]

theorem quota_decay (N : ℕ) :
    scanTheta^(300*N+140) ≤ 1 / (4 * (20:ℝ)^N) := by
  have hp := scanTheta_bounds.1
  have h30 : scanTheta^30 ≤ (37:ℝ)/50 :=
    (pow_le_pow_left₀ hp scanTheta_le 30).trans (by norm_num)
  have hu : scanTheta^300 ≤ (1:ℝ)/20 := by
    calc
      scanTheta^300 = (scanTheta^30)^10 := pow_mul scanTheta 30 10
      _ ≤ ((37:ℝ)/50)^10 := pow_le_pow_left₀ (pow_nonneg hp 30) h30 10
      _ ≤ (1:ℝ)/20 := by norm_num
  have hv : scanTheta^140 ≤ (1:ℝ)/4 :=
    (pow_le_pow_left₀ hp scanTheta_le 140).trans (by norm_num)
  rw [pow_add, pow_mul]
  calc
    _ ≤ ((1:ℝ)/20)^N * (1/4) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hu _) hv (by positivity) (by positivity)
    _ = _ := by rw [div_pow, one_pow, div_mul_div_comm, one_mul, mul_comm ((20:ℝ)^N)]

theorem block_of_fixed_quota {N : ℕ} (h : FixedQuota N) : BlockContraction N := by
  obtain ⟨R,hR⟩ := h
  refine ⟨R,?_⟩
  intro r hr a ha
  let M := 300*N+140
  let L : ℝ := 4 * 20^N
  let T : ℝ := 4^(9*r/10)
  have hL : 0 < L := by dsimp [L]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hc : L * (shortCount r a M : ℝ) ≤ T := by
    dsimp only [L, T, M]
    exact_mod_cast hR r hr a ha
  have hb : T * missProbability r a M scanTheta ≤ (shortCount r a M : ℝ) :=
    shortfall_bound (D := 3 * 3^r) a (9*r/10) M M (9*r/10,1) le_rfl
  have hm : missProbability r a M scanTheta ≤ 1 / L := by
    apply (le_div_iff₀ hL).mpr
    apply le_of_mul_le_mul_left _ hT
    rw [← mul_assoc, mul_comm _ L, mul_one]
    exact (mul_le_mul_of_nonneg_left hb hL.le).trans hc
  refine (pair_amp_le r a M scanTheta scanTheta_bounds.1 scanTheta_bounds.2.le).trans ?_
  refine (add_le_add (quota_decay N) hm).trans (le_of_eq ?_)
  dsimp only [L]
  field_simp <;> ring

/-- A uniform one-block gain, independent of the still open high quota. -/
theorem first_contraction (r a : ℕ) (hr : 18 ≤ r) (ha : ¬3 ∣ a) :
    (∑ i ∈ range (r+1), prefixAmp (pairLength r) r i a) ≤ 99/100 := by
  have hb : (4 : ℝ)^(9*r/10) * missProbability r a 1 scanTheta ≤ (shortCount r a 1 : ℝ) :=
    shortfall_bound (D := 3 * 3^r) a (9*r/10) 1 1 (9*r/10,1) le_rfl
  rw [shortCount_one r a hr ha, Nat.cast_zero] at hb
  have hm : missProbability r a 1 scanTheta ≤ 0 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^(9*r/10) by positivity)
    rw [mul_zero]
    exact hb
  refine (pair_amp_le r a 1 scanTheta scanTheta_bounds.1 scanTheta_bounds.2.le).trans ?_
  rw [pow_one]
  exact (add_le_of_nonpos_right hm).trans scanTheta_le

end CollatzRS20
