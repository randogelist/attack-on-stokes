import MasterPackage.FiniteLocalObstruction_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteEligibilityDecisionV34

open ChallengerDefinitions
open FiniteLocalObstruction

/-!
# V34 finite eligibility decision table — UNCOMPILED

The finite-local obstruction theorem permits every quantifier in affine
eligibility to be replaced by a quantifier over an explicit finite type:

* forms are indexed by the subtype of `S.forms`;
* relevant primes are indexed by `Fin (S.forms.card + 1)`;
* candidate avoiding residues are indexed by `Fin p`.

This produces an actual decidable proposition for each fixed finite affine
system. It imports neither V32 nor V33 and remains source-only pending an exact
native audit.
-/

/-- A fully finite table formulation of eligibility. -/
def FiniteEligibilityTable (S : FiniteAffineSystem) : Prop :=
  S.Nonempty ∧
  (∀ L : {L : AffineForm // L ∈ S.forms}, 0 < L.1.slope) ∧
  (∀ L : {L : AffineForm // L ∈ S.forms},
    Nat.Coprime L.1.slope L.1.intercept) ∧
  (∀ p : Fin (S.forms.card + 1), p.1.Prime →
    ∃ r : Fin p.1,
      ∀ L : {L : AffineForm // L ∈ S.forms},
        L.1.eval r.1 % p.1 ≠ 0)

instance finiteEligibilityTableDecidable (S : FiniteAffineSystem) :
    Decidable (FiniteEligibilityTable S) := by
  unfold FiniteEligibilityTable
  infer_instance

/-- The finite table is exactly the original eligibility predicate. -/
theorem ELIGIBLE_IFF_FINITE_TABLE (S : FiniteAffineSystem) :
    S.Eligible ↔ FiniteEligibilityTable S := by
  constructor
  · rintro ⟨hNonempty, hSlopes, hAdm⟩
    refine ⟨hNonempty, ?_, ?_, ?_⟩
    · intro L
      exact hSlopes L.1 L.2
    · intro L
      exact primitiveForms_of_admissible S hAdm L.1 L.2
    · intro p hp
      obtain ⟨r, hr, hAvoid⟩ := hAdm p.1 hp
      exact ⟨⟨r, hr⟩, fun L => hAvoid L.1 L.2⟩
  · rintro ⟨hNonempty, hSlopes, hPrimitive, hSmall⟩
    apply (ELIGIBLE_IFF_FINITE_LOCAL_CHECK S).2
    refine ⟨hNonempty, ?_, ?_, ?_⟩
    · intro L hL
      exact hSlopes ⟨L, hL⟩
    · intro L hL
      exact hPrimitive ⟨L, hL⟩
    · intro p hp hpcard
      let pFin : Fin (S.forms.card + 1) := ⟨p, by omega⟩
      obtain ⟨r, hAvoid⟩ := hSmall pFin hp
      exact ⟨r.1, r.2, fun L hL => hAvoid ⟨L, hL⟩⟩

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

#print axioms MasterPackage.FiniteEligibilityDecisionV34.ELIGIBLE_IFF_FINITE_TABLE
#print axioms MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision_eq_true_iff
#print axioms MasterPackage.FiniteEligibilityDecisionV34.finiteEligibilityDecision_eq_false_iff

end MasterPackage.FiniteEligibilityDecisionV34
