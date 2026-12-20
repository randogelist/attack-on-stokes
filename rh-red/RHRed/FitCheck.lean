import RHRed.Combined
import RHRed.FitAudit
import RHRed.Projection
import RHRed.FitRoute

/-! Compare the projection argument as an independent closed proof.
    Separately account for the hypothesis and the cost of discharging it. -/

private def compareFits : Lean.CoreM Unit :=
  RHRed.compete ``RHRed.windowRH ``RHRed.windowBound ``RHRed.analyticChord
    #[⟨``card_hom_lattice_eq_card_equivariant,
      ``RHRed.Projection.card_hom_lattice_eq_card_equivariant,
      `RHRed.projectionBound, `RHRed.projectionRH, true,
      `LinearMap.finrank_maxGenEigenspace_eq⟩]

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM compareFits

private def combineProjection : Lean.CoreM Unit :=
  RHRed.combine ``RHRed.combinedRH ``RHRed.projectionRH ``RHRed.projectionBound
    ``RHRed.analyticChord `RHRed.projectedRH
    #[`RHInterchange.directRH, `riemannHypothesis, `New.grh, `RHRed.viaPrimeSquares,
      `RHRed.windowRH, `RHRed.reducedRH, `card_hom_lattice_eq_card_equivariant,
      `LinearMap.finrank_maxGenEigenspace_eq,
      `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip',
      `PhragmenLindelof.vertical_strip, `Real.strictConcaveOn_sin_Icc,
      `Chebyshev.isBigO_psi_sub_theta_sqrt, `Real.log_three_near_10]
    `RHRed.projectedBound `RHRed.projectedCriterion `RHRed.Projected

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM combineProjection

example : RHInterchange.FixedPrimeBound := RHRed.projectedBound
example : RHInterchange.FixedPrimeBound → _root_.RiemannHypothesis := RHRed.projectedCriterion
example : _root_.RiemannHypothesis := RHRed.projectedRH
#print axioms RHRed.projectedRH

private def compareTwists : Lean.CoreM Unit :=
  RHRed.measureTwists ``RHRed.windowRH ``RHRed.Twist.fromPaired
    ``RHRed.Twist.singletonSupply ``RHRed.Twist.viaPaired

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM compareTwists

#check RHRed.Twist.fromPaired
#check RHRed.Twist.viaPaired
#print axioms RHRed.Twist.viaPaired
