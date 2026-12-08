import MasterPackage.FiniteLocalObstruction_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1D eligibility audit — UNCOMPILED

Primitive-root uniqueness, primitive root-count control, and global
admissibility now have dedicated Stage 1D0, Stage 1D1A, Stage 1D1B, and Stage
1D2 audits.  This final Stage 1D target checks only the finite eligibility
carrier and its transport from global admissibility.

It imports neither V32 nor V33 and carries no native work-pass,
certification, database-admission, or theorem-binary-publication claim.
-/

#check MasterPackage.FiniteLocalObstruction.FiniteEligibleCheck
#check MasterPackage.FiniteLocalObstruction.ELIGIBLE_IFF_FINITE_LOCAL_CHECK

#print axioms MasterPackage.FiniteLocalObstruction.ELIGIBLE_IFF_FINITE_LOCAL_CHECK
