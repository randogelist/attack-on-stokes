import OddZetaConditional.Zeta3CompensationBridge

/-!
Assigned-worker intermediate work-check for the one-root compensation
bridge. Existing pinned rational-denominator prerequisites are displayed
before the new combined actual-root specification.
-/

#check Rat.add_den_dvd_lcm
#print axioms Rat.add_den_dvd_lcm

#check Rat.inv_natCast_den_of_pos
#print axioms Rat.inv_natCast_den_of_pos

#check AttackOnZeta.Zeta3CompensationBridge.upperCompensated_scaled_identity
#print axioms AttackOnZeta.Zeta3CompensationBridge.upperCompensated_scaled_identity

#check AttackOnZeta.Zeta3CompensationBridge.upperCompensated_error_bounds
#print axioms AttackOnZeta.Zeta3CompensationBridge.upperCompensated_error_bounds

#check AttackOnZeta.Zeta3CompensationBridge.upperCompensated_den_dvd
#print axioms AttackOnZeta.Zeta3CompensationBridge.upperCompensated_den_dvd

#check AttackOnZeta.Zeta3CompensationBridge.upperCompensated_spec
#print axioms AttackOnZeta.Zeta3CompensationBridge.upperCompensated_spec
