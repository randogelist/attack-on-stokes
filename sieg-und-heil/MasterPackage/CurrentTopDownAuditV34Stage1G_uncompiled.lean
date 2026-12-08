import MasterPackage.GlobalLocalFactorCertificateV34_uncompiled

set_option autoImplicit false

/-!
# V34 stage-1G audit — UNCOMPILED

The exact admissibility/global-factor equivalence is audited separately by
`CurrentTopDownAuditV34Stage1G0_uncompiled`.  This target now isolates only the
finite primitive/small-factor reduction and the two eligibility transports.
It imports neither V32 nor V33.

No native work-pass, certification, database-admission, or theorem-binary-
publication claim is attached.
-/

#check MasterPackage.GlobalLocalFactorCertificateV34.ALL_PRIME_FACTOR_POSITIVITY_IFF_PRIMITIVE_AND_SMALL_FACTORS
#check MasterPackage.GlobalLocalFactorCertificateV34.ELIGIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY
#check MasterPackage.GlobalLocalFactorCertificateV34.ELIGIBLE_IFF_ALL_LOCAL_FACTOR_POSITIVITY

#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ALL_PRIME_FACTOR_POSITIVITY_IFF_PRIMITIVE_AND_SMALL_FACTORS
#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ELIGIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY
#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ELIGIBLE_IFF_ALL_LOCAL_FACTOR_POSITIVITY
