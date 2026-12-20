import RHRed.Batched
import RHRed.Ladder

/-! Compare the new mathematical chain with the earlier batched record
    after giving both the same proof compression. -/

private def measureCombined : Lean.CoreM Unit :=
  RHRed.combine ``RHRed.reducedRH ``RHRed.windowRH ``RHRed.windowBound
    ``RHRed.analyticChord `RHRed.combinedRH
    #[`RHInterchange.directRH, `riemannHypothesis, `New.grh, `RHRed.viaPrimeSquares,
      `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip',
      `PhragmenLindelof.vertical_strip, `Real.strictConcaveOn_sin_Icc,
      `Chebyshev.isBigO_psi_sub_theta_sqrt, `Real.log_three_near_10]

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM measureCombined

example : RHInterchange.FixedPrimeBound := RHRed.finalBound
example : RHInterchange.FixedPrimeBound → _root_.RiemannHypothesis := RHRed.finalCriterion
example : _root_.RiemannHypothesis := RHRed.combinedRH
#print axioms RHRed.combinedRH
