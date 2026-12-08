import MasterPackage.FiniteAdmissibilityAssemblyV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1D2 audit — UNCOMPILED

This audit isolates the exact finite global-admissibility assembly.  It depends
only on the primitive-root ribs and imports neither V32 nor V33.  It carries no
native work-pass, certification, database-admission, or theorem-binary-
publication claim.
-/

#check MasterPackage.FiniteLocalObstruction.SmallPrimeAdmissibility
#check MasterPackage.FiniteLocalObstruction.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES

#print axioms MasterPackage.FiniteLocalObstruction.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES
