import MasterPackage.FiniteEligibilityDecisionV34_uncompiled
import MasterPackage.GlobalLocalFactorCertificateV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteEligibilityReadoutV34

open ChallengerDefinitions
open FiniteLocalObstruction
open FiniteRootCountCertificateV34
open FiniteLocalFactorCertificateV34
open GlobalLocalFactorCertificateV34
open FiniteEligibilityDecisionV34

/-!
# V34 finite eligibility certificate equivalences — UNCOMPILED

This micro-rib transports Boolean success into each exact finite or local-factor
representation. Concrete proof-object extractors remain in the historical
`FiniteEligibilityReadoutV34_uncompiled` facade.

The module imports neither V32 nor V33. Source preparation is not a native work
pass, final certification, database admission, or theorem-binary publication.
-/

/-- Boolean success is exactly the finite avoiding-residue certificate. -/
theorem finiteEligibilityDecision_eq_true_iff_finite_local
    (S : FiniteAffineSystem) :
    finiteEligibilityDecision S = true ↔ FiniteEligibleCheck S :=
  (finiteEligibilityDecision_eq_true_iff S).trans
    (ELIGIBLE_IFF_FINITE_LOCAL_CHECK S)

/-- Boolean success is exactly the finite local-root-count certificate. -/
theorem finiteEligibilityDecision_eq_true_iff_finite_root_count
    (S : FiniteAffineSystem) :
    finiteEligibilityDecision S = true ↔
      FiniteRootCountEligibleCheck S :=
  (finiteEligibilityDecision_eq_true_iff S).trans
    (ELIGIBLE_IFF_FINITE_ROOT_COUNT_CHECK S)

/-- Boolean success is exactly the finite positive-factor certificate. -/
theorem finiteEligibilityDecision_eq_true_iff_finite_factor
    (S : FiniteAffineSystem) :
    finiteEligibilityDecision S = true ↔ FiniteFactorEligibleCheck S :=
  (finiteEligibilityDecision_eq_true_iff S).trans
    (ELIGIBLE_IFF_FINITE_FACTOR_CHECK S)

/-- Boolean success is exactly positivity of every prime local factor, together with the structural conditions. -/
theorem finiteEligibilityDecision_eq_true_iff_all_prime_factors
    (S : FiniteAffineSystem) :
    finiteEligibilityDecision S = true ↔
      S.Nonempty ∧ S.PositiveSlopes ∧ AllPrimeFactorPositivity S :=
  (finiteEligibilityDecision_eq_true_iff S).trans
    (ELIGIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY S)

/-- Boolean success is exactly positivity of the full local-factor sequence, together with the structural conditions. -/
theorem finiteEligibilityDecision_eq_true_iff_all_local_factors
    (S : FiniteAffineSystem) :
    finiteEligibilityDecision S = true ↔
      S.Nonempty ∧ S.PositiveSlopes ∧ AllLocalFactorPositivity S :=
  (finiteEligibilityDecision_eq_true_iff S).trans
    (ELIGIBLE_IFF_ALL_LOCAL_FACTOR_POSITIVITY S)

#print axioms MasterPackage.FiniteEligibilityReadoutV34.finiteEligibilityDecision_eq_true_iff_finite_local
#print axioms MasterPackage.FiniteEligibilityReadoutV34.finiteEligibilityDecision_eq_true_iff_finite_root_count
#print axioms MasterPackage.FiniteEligibilityReadoutV34.finiteEligibilityDecision_eq_true_iff_finite_factor
#print axioms MasterPackage.FiniteEligibilityReadoutV34.finiteEligibilityDecision_eq_true_iff_all_prime_factors
#print axioms MasterPackage.FiniteEligibilityReadoutV34.finiteEligibilityDecision_eq_true_iff_all_local_factors

end MasterPackage.FiniteEligibilityReadoutV34
