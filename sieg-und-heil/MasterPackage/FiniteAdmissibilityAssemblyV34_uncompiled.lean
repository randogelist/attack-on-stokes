import MasterPackage.FinitePrimitiveRootCountV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteLocalObstruction

open ChallengerDefinitions

/-!
# V34 finite admissibility assembly — UNCOMPILED

This Stage 1D2 rib defines the bounded small-prime condition and assembles the
exact global admissibility criterion from the earlier primitive-root ribs.  The
eligibility packaging is left to `FiniteLocalObstruction_uncompiled`.

It imports neither V32 nor V33.  No native work-pass, certification,
database-admission, or theorem-binary-publication claim is attached.
-/

/-- The finite list of local avoiding-residue checks. -/
def SmallPrimeAdmissibility (S : FiniteAffineSystem) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ S.forms.card →
    ∃ r : ℕ, r < p ∧ ∀ L ∈ S.forms, L.eval r % p ≠ 0

/-- Exact finite local obstruction criterion for arbitrary finite systems. -/
theorem ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES
    (S : FiniteAffineSystem) :
    S.Admissible ↔ PrimitiveForms S ∧ SmallPrimeAdmissibility S := by
  constructor
  · intro h
    exact ⟨primitiveForms_of_admissible S h, fun p hp _ => h p hp⟩
  · rintro ⟨hPrimitive, hSmall⟩ p hp
    by_cases hpcard : p ≤ S.forms.card
    · exact hSmall p hp hpcard
    · exact avoiding_residue_of_card_lt_prime
        S hPrimitive p hp (lt_of_not_ge hpcard)

#print axioms MasterPackage.FiniteLocalObstruction.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES

end MasterPackage.FiniteLocalObstruction
