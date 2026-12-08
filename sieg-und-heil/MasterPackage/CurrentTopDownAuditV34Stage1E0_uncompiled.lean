import MasterPackage.FiniteRootCountLocalEquivalenceV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1E0 audit — UNCOMPILED

This audit isolates the exact missing-residue/local-root-count equivalence and
its bounded small-prime transport.  It imports neither V32 nor V33 and carries
no native work-pass, certification, database-admission, or theorem-binary-
publication claim.
-/

#check MasterPackage.FiniteRootCountCertificateV34.SmallPrimeRootCountCheck
#check MasterPackage.FiniteRootCountCertificateV34.localRootCount_lt_iff_exists_avoiding_residue
#check MasterPackage.FiniteRootCountCertificateV34.SMALL_PRIME_ADMISSIBILITY_IFF_ROOT_COUNT

#print axioms MasterPackage.FiniteRootCountCertificateV34.localRootCount_lt_iff_exists_avoiding_residue
#print axioms MasterPackage.FiniteRootCountCertificateV34.SMALL_PRIME_ADMISSIBILITY_IFF_ROOT_COUNT
