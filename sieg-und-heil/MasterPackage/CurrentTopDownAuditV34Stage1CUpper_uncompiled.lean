import MasterPackage.AffineRootCountUpperBoundV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1C upper-bound audit — UNCOMPILED

This audit isolates the injection from killed residues to forms.  It depends on
Stage 1B but imports neither V32 nor V33.  It carries no native work-pass,
certification, database-admission, or binary-publication claim.
-/

#check MasterPackage.AffineRootCountUpperBoundV34.localRootCount_le_card_of_large_prime

#print axioms MasterPackage.AffineRootCountUpperBoundV34.localRootCount_le_card_of_large_prime
