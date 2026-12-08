import MasterPackage.AffineRootCountLocalArithmeticV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1C audit — UNCOMPILED

This audit contains only the eventual local-root-count identity.  Its complete
source path now avoids V32 and V33, so a future native check diagnoses only the
primitive, root, and finite-cardinality ribs.  It carries no native work-pass,
certification, database-admission, or binary-publication claim.
-/

#check MasterPackage.AffineRootCountLocalArithmeticV34.localRootCount_eq_card_of_large_prime

#print axioms MasterPackage.AffineRootCountLocalArithmeticV34.localRootCount_eq_card_of_large_prime