import MasterPackage.FiniteEligibilityTableEquivalenceV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteEligibilityDecisionV34

open ChallengerDefinitions

/-!
# V34 finite eligibility decision and Boolean readout — UNCOMPILED

The finite table proposition and its exact eligibility equivalence now live in
`FiniteEligibilityTableEquivalenceV34_uncompiled`. This historical module
contains only the direct `Decidable` transport, the executable Boolean, and its
true/false characterizations.

It imports neither V32 nor V33. Source preparation is not a native work pass,
final certification, database admission, or theorem-binary publication.
-/

/-- A direct decision procedure for eligibility, without installing a global instance. -/
def eligibleDecidable (S : FiniteAffineSystem) : Decidable S.Eligible :=
  decidable_of_iff
    (FiniteEligibilityTable S)
    (ELIGIBLE_IFF_FINITE_TABLE S).symm

/-- Executable Boolean attached to the finite table proposition. -/
def finiteEligibilityDecision (S : FiniteAffineSystem) : Bool :=
  decide (FiniteEligibilityTable S)

/-- The Boolean decision returns true exactly for eligible systems. -/
theorem finiteEligibilityDecision_eq_true_iff
    (S : FiniteAffineSystem) :
    finiteEligibilityDecision S = true ↔ S.Eligible := by
  constructor
  · intro h
    apply (ELIGIBLE_IFF_FINITE_TABLE S).2
    exact of_decide_eq_true
      (by simpa [finiteEligibilityDecision] using h)
  · intro h
    change decide (FiniteEligibilityTable S) = true
    apply decide_eq_true
    exact (ELIGIBLE_IFF_FINITE_TABLE S).1 h

/-- The Boolean decision returns false exactly for ineligible systems. -/
theorem finiteEligibilityDecision_eq_false_iff
    (S : FiniteAffineSystem) :
    finiteEligibilityDecision S = false ↔ ¬ S.Eligible := by
  constructor
  · intro h hEligible
    have htrue : finiteEligibilityDecision S = true :=
      (finiteEligibilityDecision_eq_true_iff S).2 hEligible
    rw [h] at htrue
    contradiction
  · intro h
    apply Bool.eq_false_of_not_eq_true
    intro htrue
    exact h ((finiteEligibilityDecision_eq_true_iff S).1 htrue)

#print axioms MasterPackage.FiniteEligibilityDecisionV34.eligibleDecidable
#print axioms MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision_eq_true_iff
#print axioms MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision_eq_false_iff

end MasterPackage.FiniteEligibilityDecisionV34
