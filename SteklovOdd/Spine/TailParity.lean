import Spine.ParitySplit
import Spine.TailThreshold

/-! On two equal end intervals there is no mixed term after reflection.
The even part becomes a cosine series on a single interval. -/

namespace SteklovOdd

theorem halfSeries_tail_identity (v : ℕ → ℝ) (N : ℕ) (t d : ℝ) :
    tailMass t (fun x => halfSeries v N x - d) =
      2 * (∫ x in (0 : ℝ)..(Real.pi * t / 2), oddWave (oddPart v N) N x ^ 2) +
      (∫ x in (0 : ℝ)..(Real.pi * t), (halfSeries (evenPart v N) N x - d) ^ 2) := by
  let o := oddWave (oddPart v N) N
  let e (x : ℝ) := (halfSeries (evenPart v N) N x - d) ^ 2
  have ho : Continuous (fun x => 2 * (o x)^2) :=
    continuous_const.mul ((continuous_oddWave _ _).pow 2)
  have he : Continuous (fun x : ℝ => 2 * e (2*x)) :=
    continuous_const.mul ((((continuous_halfSeries _ _).sub continuous_const).pow 2).comp
      (continuous_const.mul continuous_id))
  rw [tailMass_fold (f := fun x => halfSeries v N x - d) ((continuous_halfSeries v N).sub continuous_const)]
  calc
    _ = ∫ x in (0 : ℝ)..(Real.pi * t / 2), 2 * (o x)^2 + 2 * e (2*x) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [halfSeries_split v N, oddWave_antisymm, halfSeries_even_reflect, o, e]
      ring
    _ = _ := by
      have hh := intervalIntegral.smul_integral_comp_mul_left e (2 : ℝ)
        (a := 0) (b := Real.pi*t/2)
      rw [smul_eq_mul, mul_zero, show 2 * (Real.pi*t/2) = Real.pi*t by ring] at hh
      rw [intervalIntegral.integral_add (ho.intervalIntegrable _ _) (he.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hh]

end SteklovOdd
