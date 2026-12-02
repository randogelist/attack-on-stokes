import AHVRPrimePrincipalBoundary
import AHVRCharacterZeroFree
import AHVRPrimeMomentSeries

open Filter
open scoped Topology CompactlySupported

namespace AHVR

open PrimeReconstruction

/-- The arithmetic moment series converges to the xi log derivative at each positive
width, whose local principal parts recover the intrinsic zero statistic. -/
theorem principal_zeroCountingMeasure_from_primePowerMoments (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic
      (fun t => (primeMomentResponse (1 : DirichletCharacter ℂ 1) (width X) t).re) f)
      atTop (𝓝 (zeroStatistic (1 : DirichletCharacter ℂ 1) f)) := by
  let χ : DirichletCharacter ℂ 1 := 1
  apply (principal_zeroStatistic_from_logDerivative f).congr'
  filter_upwards [width_eventually_pos,
    width_tendsto_zero.eventually_lt_const (show (0 : ℝ) < 3 by norm_num)] with X h0 h3
  apply congrArg (fun g : ℝ → ℝ => weightedStatistic g f)
  funext t
  exact congrArg Complex.re (hasSum_primeMomentResponse_of_nonvanishing χ
    DirichletCharacter.isPrimitive_one_level_one t h0 h3 (Character.completion_ne_zero_right χ)).tsum_eq.symm

end AHVR
