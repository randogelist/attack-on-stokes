import MasterPackage.FiniteEligibilityTableEquivalenceV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1H0 audit — UNCOMPILED

This audit contains only the explicitly finite eligibility-table proposition,
its local decidability, and the exact equivalence with the original eligibility
predicate. The executable Boolean is audited separately in Stage 1H.

It imports neither V32 nor V33. No native work-pass, final-certification,
database-admission, or theorem-binary-publication claim is attached.
-/

#check MasterPackage.FiniteEligibilityDecisionV34.FiniteEligibilityTable
#check MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityTableDecidable
#check MasterPackage.FiniteEligibilityDecisionV34.ELIGIBLE_IFF_FINITE_TABLE

#print axioms MasterPackage.FiniteEligibilityDecisionV34.ELIGIBLE_IFF_FINITE_TABLE
