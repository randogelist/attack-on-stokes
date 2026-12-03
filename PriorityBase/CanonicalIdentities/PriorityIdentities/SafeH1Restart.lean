import QFASafeH1Restart.RelativeEnergyTests
import QFASafeH1Restart.FourierForcing

open MeasureTheory Set Filter
open scoped BigOperators Interval Topology

namespace MethbokeAddon.QuasiFeffermanA

open QFA.Representation QFA.Endpoints.Restart

example
    {S ν : ℝ} {a : SpatialL2} {u : Velocity} {G : WeakGradient}
    (h : LerayHopf ν a u G) (hS : 0 < S) (hν : 0 < ν) (ha : a ≠ 0) :
    Nonempty (SafeH1Restart S ν a u G) :=
  LerayHopf.exists_safe_h1_restart h hS hν ha

end MethbokeAddon.QuasiFeffermanA

#print axioms MethbokeAddon.QuasiFeffermanA.LerayHopf.exists_safe_h1_restart
#print axioms MethbokeAddon.QuasiFeffermanA.exists_restartDuhamel_half_bound
#print axioms MethbokeAddon.QuasiFeffermanA.freeHeatRestartPath_initial
#print axioms MethbokeAddon.QuasiFeffermanA.norm_freeHeatRestartPath_le
#print axioms MethbokeAddon.QuasiFeffermanA.restartConvection_time_L2
#print axioms MethbokeAddon.QuasiFeffermanA.continuousWithinAt_restartDuhamel_zero
#print axioms MethbokeAddon.QuasiFeffermanA.continuousOn_restartDuhamel
#print axioms MethbokeAddon.QuasiFeffermanA.continuousOn_restartDuhamelGradient
#print axioms MethbokeAddon.QuasiFeffermanA.exists_unique_mild_restart_in_ball
#print axioms MethbokeAddon.QuasiFeffermanA.SafeH1Restart.exists_local_mild_future
#print axioms MethbokeAddon.QuasiFeffermanA.restart_relative_transport_absorption
#print axioms MethbokeAddon.QuasiFeffermanA.restartComparisonCoefficient_integral
#print axioms MethbokeAddon.QuasiFeffermanA.eq_zero_of_restart_relative_energy
#print axioms MethbokeAddon.QuasiFeffermanA.eq_zero_of_restart_relative_balance
#print axioms MethbokeAddon.QuasiFeffermanA.LerayHopf.eq_restart_on_Icc_of_relative_balance
#print axioms MethbokeAddon.QuasiFeffermanA.WeakMomentum.tested_time_derivative
#print axioms MethbokeAddon.QuasiFeffermanA.LerayHopf.continuousOn_test_pairing
#print axioms MethbokeAddon.QuasiFeffermanA.WeakMomentum.locallyIntegrableOn_test_flux
#print axioms MethbokeAddon.QuasiFeffermanA.WeakMomentum.tested_zero_mean
#print axioms MethbokeAddon.QuasiFeffermanA.LerayHopf.test_pairing_increment
#print axioms MethbokeAddon.QuasiFeffermanA.LerayHopf.integrableOn_test_flux
#print axioms MethbokeAddon.QuasiFeffermanA.LerayHopf.test_pairing_from_initial
#print axioms MethbokeAddon.QuasiFeffermanA.LerayHopf.finite_sum_test_work
#print axioms MethbokeAddon.QuasiFeffermanA.LerayHopf.testGradientWork_L1_bound
#print axioms MethbokeAddon.QuasiFeffermanA.restartGradient_time_L2
#print axioms MethbokeAddon.QuasiFeffermanA.forcedHeatMode_energy
#print axioms MethbokeAddon.QuasiFeffermanA.forcedHeatMode_dissipation
#print axioms MethbokeAddon.QuasiFeffermanA.measurable_forcedHeatMode
#print axioms MethbokeAddon.QuasiFeffermanA.forcedHeatMode_spectral_budget
#print axioms MethbokeAddon.QuasiFeffermanA.exists_restart_forcing_fourier
#print axioms MethbokeAddon.QuasiFeffermanA.LerayHopf.finite_test_relative_energy
#print axioms MethbokeAddon.QuasiFeffermanA.LerayHopf.two_path_test_bound
#print axioms MethbokeAddon.QuasiFeffermanA.LerayHopf.tendsto_finiteTestWork
#print axioms MethbokeAddon.QuasiFeffermanA.SpatialMomentumTest.uniform_comparison_energy_rate
#print axioms MethbokeAddon.QuasiFeffermanA.uniform_initial_trace_of_test_approximation
#print axioms MethbokeAddon.QuasiFeffermanA.SpatialMomentumTest.uniform_initial_energy_rate
#print axioms MethbokeAddon.QuasiFeffermanA.SpatialMomentumTest.two_path_initial_rate
