import OddZetaConditional.Zeta3BetaAdmission

/-!
# Native work diagnostics for the constructed analytic chain

This target checks the complete analytic integration and reports the exact
declaration types and axiom dependencies of its principal exports. It is
submitted only to explicitly assigned native E workers.

The final receiving theorem remains conditional on arithmetic cofinality.
A native work pass and the dependency output are not final certification,
database admission, or a proof of that remaining arithmetic proposition.
-/

#check AttackOnZeta.Zeta3BetaOptimizer.beta_optimizer_exists
#print axioms AttackOnZeta.Zeta3BetaOptimizer.beta_optimizer_exists

#check AttackOnZeta.Zeta3BetaMinimum.beta_dual_slack_posSemidef
#print axioms AttackOnZeta.Zeta3BetaMinimum.beta_dual_slack_posSemidef

#check AttackOnZeta.Zeta3BetaAdmission.allOrderBetaAdmission
#print axioms AttackOnZeta.Zeta3BetaAdmission.allOrderBetaAdmission

#check AttackOnZeta.Zeta3BetaAdmission.strictDeterminantEnclosure
#print axioms AttackOnZeta.Zeta3BetaAdmission.strictDeterminantEnclosure

#check AttackOnZeta.Zeta3BetaAdmission.ZETA3_IRRATIONAL_OF_COFINAL_SHIFTED_CERTIFICATE
#print axioms AttackOnZeta.Zeta3BetaAdmission.ZETA3_IRRATIONAL_OF_COFINAL_SHIFTED_CERTIFICATE
