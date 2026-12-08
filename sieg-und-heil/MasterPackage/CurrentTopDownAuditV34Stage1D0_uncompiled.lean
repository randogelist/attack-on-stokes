import MasterPackage.FinitePrimitiveRootUniquenessV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1D0 audit — UNCOMPILED

This audit isolates the primitive coefficient predicate, its transport from the
passed Stage 1A theorem, and uniqueness of a root of one primitive affine form.
It imports neither V32 nor V33 and carries no native work-pass, certification,
database-admission, or binary-publication claim.
-/

#check MasterPackage.FiniteLocalObstruction.PrimitiveForms
#check MasterPackage.FiniteLocalObstruction.primitiveForms_of_admissible
#check MasterPackage.FiniteLocalObstruction.root_unique_of_primitive

#print axioms MasterPackage.FiniteLocalObstruction.primitiveForms_of_admissible
#print axioms MasterPackage.FiniteLocalObstruction.root_unique_of_primitive
