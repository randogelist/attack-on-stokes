import MasterPackage.FiniteLocalObstruction_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1D assembly audit — UNCOMPILED

Primitive-root uniqueness and primitive root-count control now have dedicated
Stage 1D0 and Stage 1D1 audits. This target checks only the small-prime
predicate and the two final finite-obstruction equivalences. It imports neither
V32 nor V33 and carries no native work-pass, certification, database-admission,
or binary-publication claim.
-/

#check MasterPackage.FiniteLocalObstruction.SmallPrimeAdmissibility
#check MasterPackage.FiniteLocalObstruction.FiniteEligibleCheck
#check MasterPackage.FiniteLocalObstruction.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES
#check MasterPackage.FiniteLocalObstruction.ELIGIBLE_IFF_FINITE_LOCAL_CHECK

#print axioms MasterPackage.FiniteLocalObstruction.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES
#print axioms MasterPackage.FiniteLocalObstruction.ELIGIBLE_IFF_FINITE_LOCAL_CHECK
