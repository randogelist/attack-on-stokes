import MasterPackage.FinitePrimitiveAvoidingResidueV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1D1B audit — UNCOMPILED

This audit isolates only the passage from the primitive root-count upper bound
to an avoiding residue when the prime exceeds the number of forms.  It imports
neither V32 nor V33 and carries no native work-pass, certification,
database-admission, or binary-publication claim.
-/

#check MasterPackage.FiniteLocalObstruction.avoiding_residue_of_card_lt_prime

#print axioms MasterPackage.FiniteLocalObstruction.avoiding_residue_of_card_lt_prime
