import MasterPackage.FiniteRootCountCertificateV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1E audit — UNCOMPILED

The exact missing-residue/root-count equivalence is audited separately by
`CurrentTopDownAuditV34Stage1E0_uncompiled`.  This target now isolates only the
global finite root-count certificate, the all-prime consequence, and the
eligibility transports.  It imports neither V32 nor V33.

No native work-pass, certification, database-admission, or theorem-binary-
publication claim is attached.
-/

#check MasterPackage.FiniteRootCountCertificateV34.FiniteRootCountEligibleCheck
#check MasterPackage.FiniteRootCountCertificateV34.all_prime_rootCount_lt_of_finite_check
#check MasterPackage.FiniteRootCountCertificateV34.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_ROOT_COUNTS
#check MasterPackage.FiniteRootCountCertificateV34.ELIGIBLE_IFF_FINITE_ROOT_COUNT_CHECK
#check MasterPackage.FiniteRootCountCertificateV34.FINITE_LOCAL_CHECK_IFF_FINITE_ROOT_COUNT_CHECK

#print axioms MasterPackage.FiniteRootCountCertificateV34.all_prime_rootCount_lt_of_finite_check
#print axioms MasterPackage.FiniteRootCountCertificateV34.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_ROOT_COUNTS
#print axioms MasterPackage.FiniteRootCountCertificateV34.ELIGIBLE_IFF_FINITE_ROOT_COUNT_CHECK
#print axioms MasterPackage.FiniteRootCountCertificateV34.FINITE_LOCAL_CHECK_IFF_FINITE_ROOT_COUNT_CHECK
