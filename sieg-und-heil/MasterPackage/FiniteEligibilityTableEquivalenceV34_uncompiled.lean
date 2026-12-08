import MasterPackage.FiniteLocalObstruction_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteEligibilityDecisionV34

open ChallengerDefinitions
open FiniteLocalObstruction

/-!
# V34 finite eligibility table equivalence — UNCOMPILED

This micro-rib contains only the finite table proposition, its local decidable
instance, and the exact equivalence with the original eligibility predicate.
The executable Boolean and its true/false readouts remain in the historical
`FiniteEligibilityDecisionV34_uncompiled` facade.

Every quantifier in the table ranges over an explicit finite type:

* forms: the subtype of `S.forms`;
* relevant primes: `Fin (S.forms.card + 1)`;
* candidate residues: `Fin p`.

The module imports neither V32 nor V33. Source preparation is not a native work
pass, final certification, database admission, or theorem-binary publication.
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

#print axioms MasterPackage.FiniteEligibilityDecisionV34.ELIGIBLE_IFF_FINITE_TABLE

end MasterPackage.FiniteEligibilityDecisionV34
