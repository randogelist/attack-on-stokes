import MasterPackage.AffineLargePrimeRootArithmeticV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1B audit — UNCOMPILED

This audit isolates the three large-prime `ZMod` root identities and reaches
them without importing V32 or V33. The retained source explicitly unfolds
`AffineForm.eval` before modular additive cancellation in `affine_root_unique`,
and installs the prime and nonzero-modulus instances before every `ZMod p`
calculation.

This revision is the hardened retry candidate if the earlier immutable r1
request stops at the folded-evaluation boundary. It carries no native work-pass,
certification, database-admission, or binary-publication claim.
-/

#check MasterPackage.AffineLargePrimeRootArithmeticV34.affine_root_exists
#check MasterPackage.AffineLargePrimeRootArithmeticV34.affine_root_unique
#check MasterPackage.AffineLargePrimeRootArithmeticV34.affine_eq_of_common_large_prime_root

#print axioms MasterPackage.AffineLargePrimeRootArithmeticV34.affine_root_exists
#print axioms MasterPackage.AffineLargePrimeRootArithmeticV34.affine_root_unique
#print axioms MasterPackage.AffineLargePrimeRootArithmeticV34.affine_eq_of_common_large_prime_root
