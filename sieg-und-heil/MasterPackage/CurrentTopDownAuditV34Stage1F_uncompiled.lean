import MasterPackage.FiniteLocalFactorCertificateV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1F audit — UNCOMPILED

The prime-local positivity/root-count equivalence is audited separately by
`CurrentTopDownAuditV34Stage1F0_uncompiled`.  This target now isolates only the
finite positive-factor admissibility assembly and its eligibility transports.
It imports neither V32 nor V33.

No native work-pass, certification, database-admission, or theorem-binary-
publication claim is attached.
-/

#check MasterPackage.FiniteLocalFactorCertificateV34.FiniteFactorEligibleCheck
#check MasterPackage.FiniteLocalFactorCertificateV34.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_FACTOR_POSITIVITY
#check MasterPackage.FiniteLocalFactorCertificateV34.ELIGIBLE_IFF_FINITE_FACTOR_CHECK
#check MasterPackage.FiniteLocalFactorCertificateV34.FINITE_ROOT_COUNT_CHECK_IFF_FINITE_FACTOR_CHECK

#print axioms MasterPackage.FiniteLocalFactorCertificateV34.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_FACTOR_POSITIVITY
#print axioms MasterPackage.FiniteLocalFactorCertificateV34.ELIGIBLE_IFF_FINITE_FACTOR_CHECK
#print axioms MasterPackage.FiniteLocalFactorCertificateV34.FINITE_ROOT_COUNT_CHECK_IFF_FINITE_FACTOR_CHECK
