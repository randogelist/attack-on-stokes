import MasterPackage.FinitePrimitiveRootCountV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1D1 audit — UNCOMPILED

This audit isolates the injection from killed residue classes to primitive
affine forms and the automatic avoiding residue beyond the finite small-prime
range. It imports neither V32 nor V33 and carries no native work-pass,
certification, database-admission, or binary-publication claim.
-/

#check MasterPackage.FiniteLocalObstruction.localRootCount_le_card_of_primitive
#check MasterPackage.FiniteLocalObstruction.avoiding_residue_of_card_lt_prime

#print axioms MasterPackage.FiniteLocalObstruction.localRootCount_le_card_of_primitive
#print axioms MasterPackage.FiniteLocalObstruction.avoiding_residue_of_card_lt_prime
