import SingularClosure.NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL

/-! Initial data, physical right trace, and positive-time regularity of the
same periodic small-data solution. -/

set_option autoImplicit false

open Filter MeasureTheory Set SingularClosure
open scoped ENNReal Topology

namespace PriorityBase

theorem H12_sigma_0_small_initialisation
    (ν : ℝ) (hν : 0 < ν) (a : CriticalSobolev 1) (ha : CriticalSigmaZero a)
    (hsmall : criticalNonlinearConstant * ‖a‖ < ν) :
    CriticalDatumAX6 ν a ∧ ∃ U : CriticalRegularSolution ν a,
      ContinuousOn U.critical (Ici 0) ∧ U.critical 0 = a ∧
      CriticalLerayHopf ν (criticalInitialPhysicalL2 a) U.lerayVelocity U.lerayGradient ∧
      U.lerayVelocity 0 =ᵐ[volume.restrict unitCube] (criticalInitialPhysicalL2 a : Field) ∧
      datumFourierCoeff (U.lerayVelocity 0) = criticalCoeff 1 a ∧
      Tendsto (fun t => eLpNorm (U.lerayVelocity t - (criticalInitialPhysicalL2 a : Field))
        2 (volume.restrict unitCube)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      U.lerayHopfUnique ∧ PositiveSmoothNSE ν U.flow.velocity U.flow.pressure := by
  obtain ⟨hax, U, hlh, hunique, hsmooth, _⟩ :=
    NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL ν hν a ha hsmall
  have hfourier : datumFourierCoeff (U.lerayVelocity 0) = criticalCoeff 1 a := by
    rw [U.lerayVelocity_zero]
    exact criticalInitialPhysicalL2_fourierCoeff a ha.reality ha.mean_zero
  exact ⟨hax, U, U.continuous, U.initial, hlh, hlh.initial, hfourier,
    hlh.strong_trace, hunique, hsmooth⟩

end PriorityBase
