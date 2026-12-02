import AHVRPrimeMomentWitness
import AHVRPrimeTaylor

noncomputable section
open Filter Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

theorem hasSum_primeMomentResponse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (t : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a < 3) :
    HasSum (primeMomentTerm χ a t) (characterResponse χ (chart a t)) :=
  hasSum_primeMomentResponse_of_nonvanishing χ hp t ha ha' (Character.completion_ne_zero_right χ)

end AHVR.PrimeReconstruction

namespace AHVR

open PrimeReconstruction

/-- The principal specialization uses the existing xi witness. -/
theorem principal_zeroCountingMeasure_from_primePowerMoments (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic
      (fun t => (primeMomentResponse (1 : DirichletCharacter ℂ 1) (width X) t).re) f)
      atTop (𝓝 (zeroStatistic (1 : DirichletCharacter ℂ 1) f)) := by
  simpa only [primeMomentResponse_eq_taylorResponse _ DirichletCharacter.isPrimitive_one_level_one] using
    principal_zeroCountingMeasure_from_taylorPrimePowers f

end AHVR
