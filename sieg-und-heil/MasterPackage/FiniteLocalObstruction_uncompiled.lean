import MasterPackage.FinitePrimitiveRootCountV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteLocalObstruction

open ChallengerDefinitions

/-!
# V34 finite local obstruction assembly — UNCOMPILED

The primitive-root and primitive root-count arguments now live in two separate
micro-ribs. This facade contains only the finite small-prime predicate and the
assembly of global admissibility and eligibility from those already named
components. It imports neither V32 nor V33 and carries no native work-pass or
certification claim.
-/

/-- The finite list of local avoiding-residue checks. -/
def SmallPrimeAdmissibility (S : FiniteAffineSystem) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ S.forms.card →
    ∃ r : ℕ, r < p ∧ ∀ L ∈ S.forms, L.eval r % p ≠ 0

/-- Eligibility expressed by structural data and finitely many local checks. -/
def FiniteEligibleCheck (S : FiniteAffineSystem) : Prop :=
  S.Nonempty ∧ S.PositiveSlopes ∧ PrimitiveForms S ∧
    SmallPrimeAdmissibility S

/-- Exact finite local obstruction criterion for arbitrary finite systems. -/
theorem ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES
    (S : FiniteAffineSystem) :
    S.Admissible ↔ PrimitiveForms S ∧ SmallPrimeAdmissibility S := by
  constructor
  · intro h
    exact ⟨primitiveForms_of_admissible S h, fun p hp _ => h p hp⟩
  · rintro ⟨hprim, hsmall⟩ p hp
    by_cases h : p ≤ S.forms.card
    · exact hsmall p hp h
    · exact avoiding_residue_of_card_lt_prime
        S hprim p hp (lt_of_not_ge h)

/-- Eligibility is equivalent to its completely finite local certificate. -/
theorem ELIGIBLE_IFF_FINITE_LOCAL_CHECK (S : FiniteAffineSystem) :
    S.Eligible ↔ FiniteEligibleCheck S := by
  constructor
  · rintro ⟨hn, hs, ha⟩
    obtain ⟨hp, hl⟩ :=
      (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES S).mp ha
    exact ⟨hn, hs, hp, hl⟩
  · rintro ⟨hn, hs, hp, hl⟩
    exact ⟨hn, hs,
      (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES S).mpr ⟨hp, hl⟩⟩

#print axioms MasterPackage.FiniteLocalObstruction.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES
#print axioms MasterPackage.FiniteLocalObstruction.ELIGIBLE_IFF_FINITE_LOCAL_CHECK

end MasterPackage.FiniteLocalObstruction
