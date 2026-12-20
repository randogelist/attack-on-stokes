import RHRedPrimeRootDisc.Spine.Boundary
import RHRedPrimeRootDisc.Spine.Multiplier
import RHRedPrimeRootDisc.Spine.Budget

/-! The maximum modulus principle forces a weighted mass excess somewhere
in the prescribed interval. The threshold is independent of its position. -/

namespace RHRedPrimeRootDisc

open Filter

private theorem boundary_peak {R : ℝ} (hR : 0 < R) (H : ℂ → ℂ) (hH : H 0 = 1)
    (hd : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ H z) :
    ∃ z : ℂ, ‖z‖ = R ∧ 1 ≤ ‖H z‖ := by
  have hd' : DifferentiableOn ℂ H (Metric.closedBall 0 R) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (hd z hz).differentiableWithinAt
  have hc : DiffContOnCl ℂ H (Metric.ball 0 R) := hd'.diffContOnCl_ball le_rfl
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  obtain ⟨z, hz, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (f := H) (U := Metric.ball 0 R) Metric.isBounded_ball ⟨0, h0⟩ hc
  have hle : ‖H 0‖ ≤ ‖H z‖ := hmax (subset_closure h0)
  rw [hH, norm_one] at hle
  refine ⟨z, ?_, hle⟩
  simpa only [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hz

/-- Every sufficiently wide logarithmic interval has an initial segment
with positive normalized von Mangoldt mass in the class 1 modulo M^k. -/
theorem disc_mass (M B : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in Filter.atTop, ∀ k : ℕ, 1 < k → ((M ^ k : ℕ) : ℝ) ≤ W ^ B →
      ∀ U : ℝ, W ≤ U → ∃ y : ℝ, Real.exp U < y ∧ y ≤ Real.exp (U + W) ∧
        (2 / 5 : ℝ) * y < ∑ n ∈ Finset.Ioc ⌊Real.exp U⌋₊ ⌊y⌋₊, coeff (M ^ k) n := by
  let m := 2 * B + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨C, hC, hmult⟩ := multiplier_bounds m hm
  filter_upwards [disc_series M B hM, disc_budget B hC, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (1 : ℝ))]
    with W hseries hbudget hW hroot k hk hq U hU
  obtain ⟨F, hF0, hF, hsum⟩ := hseries k hk hq
  let q := M ^ k
  let D := W / 2
  let V := U + D
  let R := (Real.sqrt W)⁻¹
  have hD : 0 ≤ D := by unfold D; positivity
  have hV : D ≤ V := by unfold V; linarith only [hW, hU]
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr hW)
  have hsmall : R < 1 := by
    unfold R
    rw [← one_div, div_lt_one (Real.sqrt_pos.mpr hW)]
    exact hroot
  by_contra hn
  have low : ∀ t ∈ Set.Icc (Real.exp (V - D)) (Real.exp (V + D)),
      (∑ n ∈ Finset.Ioc ⌊Real.exp (V - D)⌋₊ ⌊t⌋₊, coeff q n) ≤ 2 / 5 * t := by
    have hleft : V - D = U := by unfold V; ring
    have hright : V + D = U + W := by unfold V D; ring
    rw [hleft, hright]
    intro t ht
    rcases ht.1.eq_or_lt with he | hlt
    · subst t
      rw [Finset.Ioc_self, Finset.sum_empty]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5) (Real.exp_pos U).le
    · exact le_of_not_gt fun h => hn ⟨t, hlt, ht.2, h⟩
  let H := fun z : ℂ => multiplier m R z *
    (Complex.exp ((V : ℂ) * z) * (F z - z * piece (coeff q) 0 (Real.exp V) z))
  have hH : H 0 = 1 := by simp [H, multiplier_zero hm hR, hF0]
  have hd : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ H z := by
    intro z hz
    have he : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((V : ℂ) * w)) z := by fun_prop
    have hi : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
    exact (multiplier_diff hm hR hz).mul
      (he.mul ((hF z hz).1.sub (hi.mul (piece_diff (coeff q) 0 (Real.exp V) z))))
  obtain ⟨z, hz, hpeak⟩ := boundary_peak hR H hH hd
  unfold H at hpeak
  rw [norm_mul] at hpeak
  obtain ⟨hlin, hpow⟩ := hmult R hR z hz
  rcases (abs_nonneg z.re).eq_or_lt with hs | hs
  · rw [← hs, zero_div, mul_zero] at hlin
    rw [le_antisymm hlin (norm_nonneg _), zero_mul] at hpeak
    exact zero_lt_one.not_ge hpeak
  · have hb := boundary q (F := F) hD hV hsmall hz hs (hF z hz.le).2 (hsum z) low
    have ht := norm_nonneg (multiplier m R z)
    have hlt := hbudget q hq |z.re| R ‖multiplier m R z‖ rfl hs
      (z.abs_re_le_norm.trans hz.le) ht hlin hpow
    exact hlt.not_ge (hpeak.trans (mul_le_mul_of_nonneg_left hb ht))

end RHRedPrimeRootDisc
