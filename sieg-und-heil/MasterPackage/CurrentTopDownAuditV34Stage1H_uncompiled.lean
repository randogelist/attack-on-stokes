import MasterPackage.FiniteEligibilityDecisionV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1H audit — UNCOMPILED

This audit isolates the genuinely finite decision-table formulation of affine
eligibility, its direct `Decidable` term, and its Boolean readout. The direct
decision term transports decidability from the finite table through the
correctly oriented equivalence
`FiniteEligibilityTable S ↔ S.Eligible`.

It imports neither V32 nor V33 and carries no native work-pass,
certification, database-admission, or binary-publication claim.
-/

#check MasterPackage.FiniteEligibilityDecisionV34.FiniteEligibilityTable
#check MasterPackage.FiniteEligibilityDecisionV34.eligibleDecidable
#check MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision
#check MasterPackage.FiniteEligibilityDecisionV34.ELIGIBLE_IFF_FINITE_TABLE
#check MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision_eq_true_iff
#check MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision_eq_false_iff

#print axioms MasterPackage.FiniteEligibilityDecisionV34.eligibleDecidable
#print axioms MasterPackage.FiniteEligibilityDecisionV34.ELIGIBLE_IFF_FINITE_TABLE
#print axioms MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision_eq_true_iff
#print axioms MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision_eq_false_iff
