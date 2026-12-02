import AHVRPrimePrincipalGerm
import AHVRPrimePrincipalMoments
import Lean

open Filter AHVR.PrimeReconstruction
open scoped Topology CompactlySupported

namespace PriorityBase.AHVRPNT

/-- At conductor one, continued prime powers and prime-power moments recover
the analytic zero statistic. Release endpoints A21 and A28 use the local
principal parts of the completed xi function. -/
theorem principal_reconstruction :
    ContinuedPrimeReconstruction (1 : DirichletCharacter ℂ 1) ∧
    ∀ f : C_c(ℝ, ℝ),
      Tendsto (fun X : ℕ => weightedStatistic
        (fun t => (primeMomentResponse (1 : DirichletCharacter ℂ 1) (width X) t).re) f)
        atTop (𝓝 (zeroStatistic (1 : DirichletCharacter ℂ 1) f)) :=
  ⟨AHVR.principal_zeroCountingMeasure_from_continuedPrimePowers,
   AHVR.principal_zeroCountingMeasure_from_primePowerMoments⟩

#print axioms principal_reconstruction

run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in (← Lean.collectAxioms ``principal_reconstruction) do
    unless allowed.contains ax do
      throwError "Unexpected axiom in the AHVRPNT principal amendment: {ax}"

end PriorityBase.AHVRPNT
