import LeanerEndpointMap.Spine.Audit
import QuasiFeffermanB.Endpoints.Root
import XRegular.QFAFromQFB
import XRegular.QFAFiniteHorizon
import XRegular.QFAEnergyApproximation
import QFASafeH1Restart.Endpoint
import MethbokeAddon.WeakFouriermanB.WeakFouriermanB
import MethbokeAddon.EhrenfestObstruction.EventualEnstrophyBound
import MethbokeAddon.QuasiFeffermanA.PhysicalH1SigmaSectors
import MethbokeAddon.FDSNR3.SchwartzPhase

set_option autoImplicit false
set_option pp.fullNames true

-- S01 · Periodic 3D energy data, ν > 0. Existence and the smooth-tail, energy-equality and restart conclusions at their specified cutoffs.
#check @QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED
run_cmd LeanerEndpointMap.auditEndpoint "S01" ``QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED

-- S02 · Every qualifying periodic path after cutoff admits local whole-space mild approximations on each prescribed ball.
#check @AttackOnStokes.QFAEquivalence3.qfa_from_qfb_datum
run_cmd LeanerEndpointMap.auditEndpoint "S02" ``AttackOnStokes.QFAEquivalence3.qfa_from_qfb_datum

-- S03 · For ν,H > 0, sufficiently small H¹ data admit a common finite mild interval extending H beyond cutoff and uniqueness in the stated ball.
#check @AttackOnStokes.QFAEquivalence3.QFA_finite_horizon
run_cmd LeanerEndpointMap.auditEndpoint "S03" ``AttackOnStokes.QFAEquivalence3.QFA_finite_horizon

-- S04 · Local whole-space mild window for every solenoidal H¹ datum at positive viscosity.
#check @AttackOnStokes.QFAEquivalence3.qfa_h1_local
run_cmd LeanerEndpointMap.auditEndpoint "S04" ``AttackOnStokes.QFAEquivalence3.qfa_h1_local

-- S05 · Finite-energy data admit arbitrarily close mild approximations on positive windows whose durations may shrink.
#check @AttackOnStokes.QFAEquivalence3.qfa_energy_approximation
run_cmd LeanerEndpointMap.auditEndpoint "S05" ``AttackOnStokes.QFAEquivalence3.qfa_energy_approximation

-- S06 · Safe H¹ restart from a supplied whole-space Leray–Hopf path for nonzero initial data and S,ν > 0.
#check @MethbokeAddon.QuasiFeffermanA.LerayHopf.exists_safe_h1_restart
run_cmd LeanerEndpointMap.auditEndpoint "S06" ``MethbokeAddon.QuasiFeffermanA.LerayHopf.exists_safe_h1_restart

-- S07 · Smooth admissible periodic data have a maximal classical front, possibly with finite lifetime.
#check @MethbokeAddon.WeakFouriermanB.smooth_datum_maximal_classical_front_exists
run_cmd LeanerEndpointMap.auditEndpoint "S07" ``MethbokeAddon.WeakFouriermanB.smooth_datum_maximal_classical_front_exists

-- S08 · Given a smooth front and an earlier horizon, all sufficiently large canonical cutoffs have uniformly bounded enstrophy there.
#check @MethbokeAddon.EhrenfestObstruction.initial_front_eventual_canonical_enstrophy_bound
run_cmd LeanerEndpointMap.auditEndpoint "S08" ``MethbokeAddon.EhrenfestObstruction.initial_front_eventual_canonical_enstrophy_bound

-- S09 · The six physical solenoidal H¹ sectors preserve the sum of squared norms.
#check @MethbokeAddon.QuasiFeffermanA.sum_norm_physicalH1SigmaSector_sq
run_cmd LeanerEndpointMap.auditEndpoint "S09" ``MethbokeAddon.QuasiFeffermanA.sum_norm_physicalH1SigmaSector_sq

-- S10 · The specified odd smooth compactly supported phase preserves each helical power of a real Schwartz field.
#check @MethbokeAddon.FDSNR3.phaseSlice_helicalPower
run_cmd LeanerEndpointMap.auditEndpoint "S10" ``MethbokeAddon.FDSNR3.phaseSlice_helicalPower
