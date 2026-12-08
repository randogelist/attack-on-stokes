import MasterPackage.FiniteEligibilityDecisionV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1H audit — UNCOMPILED

Stage 1H0 audits the finite table and its eligibility equivalence. This audit
contains only the direct `Decidable` transport, executable Boolean, and the
Boolean true/false characterizations.

It imports neither V32 nor V33. No native work-pass, final-certification,
database-admission, or theorem-binary-publication claim is attached.
-/

#check MasterPackage.FiniteEligibilityDecisionV34.eligibleDecidable
#check MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision
#check MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision_eq_true_iff
#check MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision_eq_false_iff

#print axioms MasterPackage.FiniteEligibilityDecisionV34.eligibleDecidable
#print axioms MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision_eq_true_iff
#print axioms MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision_eq_false_iff
