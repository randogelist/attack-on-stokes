import AHVRPrimeMomentSeries
import AHVRPrimeTaylorWitness

open Filter Set
open scoped Topology CompactlySupported

namespace AHVR

open PrimeReconstruction

/-- The prime-power moment reconstruction uses absolute convergence at 2+it,
then Taylor summation, then weak convergence at the critical line. -/
theorem zeroCountingMeasure_from_primePowerMoments (hAHVR : ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic (fun t => (primeMomentResponse χ (width X) t).re) f)
      atTop (𝓝 (zeroStatistic χ f)) := by
  simpa only [primeMomentResponse_eq_taylorResponse χ hp] using
    zeroCountingMeasure_from_taylorPrimePowers hAHVR χ hp f

end AHVR
