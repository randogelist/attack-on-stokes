import MasterPackage.FinitePrimitiveAvoidingResidueV34_uncompiled

set_option autoImplicit false

/-!
# V34 primitive root-count compatibility facade — UNCOMPILED

The Stage 1D1 proof is now divided into two exact diagnostic ribs:

* `FinitePrimitiveRootCountUpperV34_uncompiled` proves that killed residue
  classes inject into primitive affine forms;
* `FinitePrimitiveAvoidingResidueV34_uncompiled` converts that cardinal bound
  into an avoiding residue beyond the finite small-prime range.

Both declarations remain in `MasterPackage.FiniteLocalObstruction`, so all
historical downstream imports and theorem names are preserved.  No native
work-pass, certification, database-admission, or binary-publication claim is
attached.
-/

#check MasterPackage.FiniteLocalObstruction.localRootCount_le_card_of_primitive
#check MasterPackage.FiniteLocalObstruction.avoiding_residue_of_card_lt_prime

#print axioms MasterPackage.FiniteLocalObstruction.localRootCount_le_card_of_primitive
#print axioms MasterPackage.FiniteLocalObstruction.avoiding_residue_of_card_lt_prime
