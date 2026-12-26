import Spine.MixedTail

/-! At center zero, reflection fixes the second cosine and reverses the first. -/

namespace SteklovOdd

theorem continuous_pairWave (a b : ℝ) : Continuous (pairWave a b) :=
  (continuous_const.mul Real.continuous_cos).add
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

theorem excess_pair_fold (t b q : ℝ) :
    excessCost (pairWave 1 b) t 0 q = q * (Real.pi*t) +
      ∫ x in (0 : ℝ)..(Real.pi/2), max ((Real.cos x + b*Real.cos (2*x))^2-q) 0 +
        max ((Real.cos x - b*Real.cos (2*x))^2-q) 0 := by
  let g (x : ℝ) := max ((pairWave 1 b x)^2 - q) 0
  have hg : Continuous g := (((continuous_pairWave 1 b).pow 2).sub continuous_const).max
    continuous_const
  have hr : Continuous (fun x => g (Real.pi - x)) := hg.comp (continuous_const.sub continuous_id)
  have he (x : ℝ) : pairWave 1 b (Real.pi-x) = -(Real.cos x - b*Real.cos (2*x)) := by
    rw [pairWave, Real.cos_pi_sub, mul_sub, Real.cos_two_pi_sub]
    ring
  have hf : (∫ x in (0 : ℝ)..Real.pi, g x) =
      ∫ x in (0 : ℝ)..Real.pi/2, g x + g (Real.pi-x) := by
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left g, sub_zero,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  simp only [excessCost, sub_zero]
  apply congrArg (fun z => q * (Real.pi*t) + z)
  refine hf.trans ?_
  apply intervalIntegral.integral_congr
  intro x _
  simp only [g, he, neg_sq]
  simp only [pairWave, one_mul]

end SteklovOdd
