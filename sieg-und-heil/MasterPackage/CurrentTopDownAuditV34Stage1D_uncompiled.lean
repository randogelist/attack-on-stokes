import MasterPackage.FiniteLocalObstruction_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1D audit — UNCOMPILED

This audit isolates the exact finite local obstruction criterion for affine
systems. It imports only the literal affine definitions through
`FiniteLocalObstruction_uncompiled`; it does not depend on V32 or V33.

No native work-pass, certification, database-admission, or binary-publication
claim is attached.
-/

#check MasterPackage.FiniteLocalObstruction.PrimitiveForms
#check MasterPackage.FiniteLocalObstruction.SmallPrimeAdmissibility
#check MasterPackage.FiniteLocalObstruction.FiniteEligibleCheck

#check MasterPackage.FiniteLocalObstruction.primitiveForms_of_admissible
#check MasterPackage.FiniteLocalObstruction.root_unique_of_primitive
#check MasterPackage.FiniteLocalObstruction.localRootCount_le_card_of_primitive
#check MasterPackage.FiniteLocalObstruction.avoiding_residue_of_card_lt_prime
#check MasterPackage.FiniteLocalObstruction.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES
#check MasterPackage.FiniteLocalObstruction.ELIGIBLE_IFF_FINITE_LOCAL_CHECK

#print axioms MasterPackage.FiniteLocalObstruction.primitiveForms_of_admissible
#print axioms MasterPackage.FiniteLocalObstruction.root_unique_of_primitive
#print axioms MasterPackage.FiniteLocalObstruction.localRootCount_le_card_of_primitive
#print axioms MasterPackage.FiniteLocalObstruction.avoiding_residue_of_card_lt_prime
#print axioms MasterPackage.FiniteLocalObstruction.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES
#print axioms MasterPackage.FiniteLocalObstruction.ELIGIBLE_IFF_FINITE_LOCAL_CHECK
