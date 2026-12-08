import MasterPackage.AffineRootCountLocalArithmeticV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1C aggregate audit — UNCOMPILED

The two cardinal bounds have independent audit targets.  This aggregate audit
checks both bounds and their antisymmetry assembly.  Its complete source path
imports neither V32 nor V33.  It carries no native work-pass, certification,
database-admission, or binary-publication claim.
-/

#check MasterPackage.AffineRootCountUpperBoundV34.localRootCount_le_card_of_large_prime
#check MasterPackage.AffineRootCountLowerBoundV34.card_le_localRootCount_of_large_prime
#check MasterPackage.AffineRootCountLocalArithmeticV34.localRootCount_eq_card_of_large_prime

#print axioms MasterPackage.AffineRootCountUpperBoundV34.localRootCount_le_card_of_large_prime
#print axioms MasterPackage.AffineRootCountLowerBoundV34.card_le_localRootCount_of_large_prime
#print axioms MasterPackage.AffineRootCountLocalArithmeticV34.localRootCount_eq_card_of_large_prime
