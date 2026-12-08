import MasterPackage.FiniteLocalFactorPositivityEquivalenceV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1F0 audit — UNCOMPILED

This audit isolates strict positivity of one prime local factor, its exact
root-count characterization, and the bounded small-prime transport.  It imports
neither V32 nor V33 and carries no native work-pass, certification, database-
admission, or theorem-binary-publication claim.
-/

#check MasterPackage.FiniteLocalFactorCertificateV34.SmallPrimeFactorPositivity
#check MasterPackage.FiniteLocalFactorCertificateV34.singularFactor_pos_iff_localRootCount_lt
#check MasterPackage.FiniteLocalFactorCertificateV34.SMALL_PRIME_ROOT_COUNT_IFF_FACTOR_POSITIVITY

#print axioms MasterPackage.FiniteLocalFactorCertificateV34.singularFactor_pos_iff_localRootCount_lt
#print axioms MasterPackage.FiniteLocalFactorCertificateV34.SMALL_PRIME_ROOT_COUNT_IFF_FACTOR_POSITIVITY
