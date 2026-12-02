import AHVRPrimeTaylorSeries
import AHVRPrimeGermWitness

open Filter Set
open scoped Topology CompactlySupported

namespace AHVR

open PrimeReconstruction

/-- First the normalized prime cutoffs define the Euler germ, then its Taylor
series is summed, then the positive width shrinks. No boundary tail estimate
for a single finite prime sum is required in this order of limits. -/
theorem zeroCountingMeasure_from_taylorPrimePowers_of_witness
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {ι : Type} {γ : ι → ℝ} (w : CharacterWitness χ ι γ) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic (fun t => (taylorPrimeResponse χ (width X) t).re) f)
      atTop (𝓝 (zeroStatistic χ f)) := by
  apply (zeroStatistic_from_logDerivative χ w f).congr'
  filter_upwards [width_eventually_pos,
    width_tendsto_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 3 by norm_num))] with X h0 h3
  have ht : (fun t => (taylorPrimeResponse χ (width X) t).re) = exactResponse χ X := by
    funext t
    exact congrArg Complex.re ((hasSum_taylorPrimeResponse_of_nonvanishing χ hp t h0 h3 w.completion_ne_zero_right).tsum_eq)
  rw [ht]

theorem zeroCountingMeasure_from_taylorPrimePowers (hAHVR : ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic (fun t => (taylorPrimeResponse χ (width X) t).re) f)
      atTop (𝓝 (zeroStatistic χ f)) := by
  obtain ⟨ι, γ, w⟩ := hAHVR q χ hp
  exact zeroCountingMeasure_from_taylorPrimePowers_of_witness χ hp w f

end AHVR
