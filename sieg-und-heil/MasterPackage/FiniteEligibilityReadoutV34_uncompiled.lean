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
# V34 finite eligibility Boolean readouts — UNCOMPILED

The finite-table Boolean is not merely equivalent to the original eligibility
predicate. Through the exact finite certificate chain, the same Boolean result
can be consumed as any of the following proof objects:

* the finite avoiding-residue certificate;
* the finite local-root-count certificate;
* the finite positive-Euler-factor certificate;
* positivity of every prime local factor;
* positivity of the full totalized local-factor sequence.

This file imports neither V32 nor V33. It remains source-only pending an exact
native audit.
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

/-- A successful finite-table check yields strict positivity of every literal local factor. -/
theorem singularFactor_pos_of_finiteEligibilityDecision
    (S : FiniteAffineSystem)
    (h : finiteEligibilityDecision S = true)
    (p : ℕ) :
    0 < S.singularFactor p :=
  ((finiteEligibilityDecision_eq_true_iff_all_local_factors S).1 h).2.2 p

/-- A successful finite-table check yields the global admissibility witness. -/
theorem admissible_of_finiteEligibilityDecision
    (S : FiniteAffineSystem)
    (h : finiteEligibilityDecision S = true) :
    S.Admissible :=
  ((finiteEligibilityDecision_eq_true_iff S).1 h).2.2

#print axioms MasterPackage.FiniteEligibilityReadoutV34.finiteEligibilityDecision_eq_true_iff_finite_local
#print axioms MasterPackage.FiniteEligibilityReadoutV34.finiteEligibilityDecision_eq_true_iff_finite_root_count
#print axioms MasterPackage.FiniteEligibilityReadoutV34.finiteEligibilityDecision_eq_true_iff_finite_factor
#print axioms MasterPackage.FiniteEligibilityReadoutV34.finiteEligibilityDecision_eq_true_iff_all_prime_factors
#print axioms MasterPackage.FiniteEligibilityReadoutV34.finiteEligibilityDecision_eq_true_iff_all_local_factors
#print axioms MasterPackage.FiniteEligibilityReadoutV34.singularFactor_pos_of_finiteEligibilityDecision
#print axioms MasterPackage.FiniteEligibilityReadoutV34.admissible_of_finiteEligibilityDecision

end MasterPackage.FiniteEligibilityReadoutV34
