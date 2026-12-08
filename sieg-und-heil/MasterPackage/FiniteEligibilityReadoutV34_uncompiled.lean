import MasterPackage.FiniteEligibilityCertificateEquivalencesV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteEligibilityReadoutV34

open ChallengerDefinitions
open GlobalLocalFactorCertificateV34
open FiniteEligibilityDecisionV34

/-!
# V34 finite eligibility proof-object extractors — UNCOMPILED

The Boolean-to-certificate equivalences now live in
`FiniteEligibilityCertificateEquivalencesV34_uncompiled`. This historical
facade contains only the concrete global admissibility and local-factor
positivity extractors.

It imports neither V32 nor V33. Source preparation is not a native work pass,
final certification, database admission, or theorem-binary publication.
-/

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

#print axioms MasterPackage.FiniteEligibilityReadoutV34.singularFactor_pos_of_finiteEligibilityDecision
#print axioms MasterPackage.FiniteEligibilityReadoutV34.admissible_of_finiteEligibilityDecision

end MasterPackage.FiniteEligibilityReadoutV34
