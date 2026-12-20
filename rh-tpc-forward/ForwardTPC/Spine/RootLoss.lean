import AttackOnTPC.RHTPC.Spine.DiscreteMargin

/-!
# A negligible twice-summed square-root loss

After a fixed cutoff the reciprocal logarithm is uniformly small.
Bound the remaining reciprocal square root by a telescoping difference.
The finite prefix then contributes at most a constant times n.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

def rootLoss (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 n,
    ((n:ℝ) + 1 - (j:ℝ)) * (Real.sqrt (j:ℝ))⁻¹ * (Real.log (j:ℝ))⁻¹

private def rootWeightSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 n, (Real.sqrt (j:ℝ))⁻¹ * (Real.log (j:ℝ))⁻¹

private theorem rootLoss_le (n : ℕ) :
    rootLoss n ≤ (n:ℝ) * rootWeightSum n := by
  unfold rootLoss rootWeightSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h2 := (Finset.mem_Icc.mp hj).1
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hl := Real.log_nonneg h1
  rw [← mul_assoc (n:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity))
    (inv_nonneg.mpr hl)

private theorem invSqrt_step (n : ℕ) :
    (Real.sqrt (n+1 : ℕ))⁻¹ ≤
      2 * (Real.sqrt (n+1 : ℕ) - Real.sqrt (n:ℝ)) := by
  have hn : (0:ℝ) < (↑(n+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hp := Real.sqrt_pos.mpr hn
  rw [← one_div,div_le_iff₀ hp]
  have h0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have h1 := Real.sq_sqrt hn.le
  have hc : (↑(n+1 : ℕ) : ℝ) = (n:ℝ) + 1 := Nat.cast_succ n
  linarith only [h0,h1,hc,sq_nonneg (Real.sqrt (n+1 : ℕ) - Real.sqrt (n:ℝ))]

private theorem rootWeight_step {n : ℕ} (hn : 2 ≤ n) :
    rootWeightSum (n+1) = rootWeightSum n +
      (Real.sqrt (n+1 : ℕ))⁻¹ * (Real.log (n+1 : ℕ))⁻¹ := by
  have he : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold rootWeightSum
  rw [he, Finset.sum_insert (by simp), add_comm]

private theorem rootWeightSum_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, rootWeightSum n ≤ ε * Real.sqrt n := by
  have h4 : 0 < ε/4 := by positivity
  have h2 : 0 < ε/2 := by positivity
  have ht : Tendsto (fun j : ℕ => Real.log (j:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((ht.eventually (eventually_ge_atTop ((ε/4)⁻¹))).and (eventually_ge_atTop (2:ℕ)))
  have hb (n : ℕ) (hn : N ≤ n) :
      rootWeightSum n ≤ rootWeightSum N + ε/2 * Real.sqrt n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ n hn ih =>
      have hnl : (ε/4)⁻¹ ≤ Real.log (n+1:ℕ) := (hN (n+1) (hn.trans (Nat.le_succ n))).1
      have hl := inv_anti₀ (inv_pos.mpr h4) hnl
      rw [inv_inv] at hl
      have hlog := mul_le_mul_of_nonneg_left hl
        (inv_nonneg.mpr (Real.sqrt_nonneg (↑(n+1:ℕ) : ℝ)))
      have hs := mul_le_mul_of_nonneg_right (invSqrt_step n) h4.le
      rw [rootWeight_step (hN n hn).2]
      linarith only [ih,hlog,hs]
  obtain ⟨M,hM⟩ := exists_nat_gt ((rootWeightSum N / (ε/2))^2)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M] with n hn hm
  have hs : rootWeightSum N / (ε/2) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (hM.le.trans (Nat.cast_le.mpr hm))
  linarith only [hb n hn, (div_le_iff₀ h2).mp hs]

theorem rootLoss_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, rootLoss n ≤ ε * ((n:ℝ) * Real.sqrt n) := by
  filter_upwards [rootWeightSum_small hε] with n hn
  refine (rootLoss_le n).trans ?_
  rw [mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)

theorem rootLoss_mul_small {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, K * rootLoss n ≤ ε * ((n:ℝ) * Real.sqrt n) := by
  rcases hK.eq_or_lt with h | h
  · subst K
    filter_upwards with n
    rw [zero_mul]
    positivity
  · filter_upwards [rootLoss_small (div_pos hε h)] with n hn
    have hu := mul_le_mul_of_nonneg_left hn h.le
    rwa [← mul_assoc, mul_div_cancel₀ _ h.ne'] at hu

end AttackOnTPC.RHTPC
