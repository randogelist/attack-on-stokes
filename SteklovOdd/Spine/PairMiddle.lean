import Spine.PairMiddlePoint
import Spine.PairFold
import Spine.CosinePrimitive

/-! Folding at π/4 leaves a linear combination of cos(2x) and cos²(2x).
The resulting estimate applies to every real second coefficient. -/

namespace SteklovOdd

private theorem continuous_pairMiddleValue (b : ℝ) : Continuous (pairMiddleValue b) := by
  have hc : Continuous (fun x : ℝ => b * Real.cos (2 * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  unfold pairMiddleValue
  exact ((((Real.continuous_cos.add hc).pow 2).sub continuous_const).max continuous_const).add
    ((((Real.continuous_cos.sub hc).pow 2).sub continuous_const).max continuous_const)

private theorem continuous_pair_majorant (A B : ℝ) :
    Continuous (fun x : ℝ => A * Real.cos (2 * x) + B * Real.cos (2 * x) ^ 2) := by
  have hc : Continuous (fun x : ℝ => Real.cos (2 * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  exact (continuous_const.mul hc).add (continuous_const.mul (hc.pow 2))

private theorem integral_pair_majorant (A B : ℝ) :
    (∫ x in (0 : ℝ)..(Real.pi / 4), A * Real.cos (2 * x) + B * Real.cos (2 * x) ^ 2) =
      A / 2 + B * (Real.pi / 8) := by
  have hd (x : ℝ) : HasDerivAt
      (fun z : ℝ => A * (Real.sin (2 * z) / 2) + B * (z / 2 + Real.sin (4 * z) / 8))
      (A * Real.cos (2 * x) + B * Real.cos (2 * x) ^ 2) x := by
    have he : A * (Real.cos (2 * x) * (2 * 1) / 2) +
        B * (1 / 2 + Real.cos (4 * x) * (4 * 1) / 8) =
        A * Real.cos (2 * x) + B * Real.cos (2 * x) ^ 2 := by
      rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul (2 * x)]
      ring
    rw [← he]
    exact ((((hasDerivAt_id' x).const_mul 2).sin.div_const 2).const_mul A).add
      ((((hasDerivAt_id' x).div_const 2).add
        (((hasDerivAt_id' x).const_mul 4).sin.div_const 8)).const_mul B)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((continuous_pair_majorant A B).intervalIntegrable _ _),
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    show 4 * (Real.pi / 4) = Real.pi by ring,
    Real.sin_pi_div_two, Real.sin_pi]
  simp only [mul_zero, Real.sin_zero]
  ring

theorem pair_middle_integral (b : ℝ) :
    (∫ x in (0 : ℝ)..(Real.pi / 2), pairMiddleValue b x) ≤
      1 / 2 + (1 + 3 * Real.pi / 8) * b ^ 2 := by
  have hc := continuous_pairMiddleValue b
  have hr : Continuous (fun x : ℝ => pairMiddleValue b (Real.pi / 2 - x)) :=
    hc.comp (continuous_const.sub continuous_id)
  have he : (∫ x in (0 : ℝ)..(Real.pi / 2), pairMiddleValue b x) =
      ∫ x in (0 : ℝ)..(Real.pi / 4),
        pairMiddleValue b x + pairMiddleValue b (Real.pi / 2 - x) := by
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left (pairMiddleValue b), sub_zero,
      show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring,
      intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [he]
  calc
    _ ≤ ∫ x in (0 : ℝ)..(Real.pi / 4),
        (1 + 2 * b ^ 2) * Real.cos (2 * x) + 3 * b ^ 2 * Real.cos (2 * x) ^ 2 := by
      refine intervalIntegral.integral_mono_on
        (show (0 : ℝ) ≤ Real.pi / 4 by linarith only [Real.pi_pos])
        ((hc.add hr).intervalIntegrable _ _)
        ((continuous_pair_majorant (1 + 2 * b ^ 2) (3 * b ^ 2)).intervalIntegrable _ _) ?_
      intro x hx
      exact pair_middle_point b x hx
    _ = _ := by
      rw [integral_pair_majorant]
      ring

theorem pair_middle (t b : ℝ) (ha : Real.pi * t + 1 ≤ Real.pi * oddCosRecip t)
    (hb : 1 + 3 * Real.pi / 8 ≤ Real.pi * oddCosRecip t) :
    excessCost (pairWave 1 b) t 0 (1 / 2) ≤
      oddCosRecip t * (Real.pi / 2 * (1 + 2 * b ^ 2)) := by
  rw [excess_pair_fold]
  change 1 / 2 * (Real.pi * t) + (∫ x in (0 : ℝ)..(Real.pi / 2), pairMiddleValue b x) ≤ _
  linarith only [ha, mul_le_mul_of_nonneg_right hb (sq_nonneg b), pair_middle_integral b]

end SteklovOdd
