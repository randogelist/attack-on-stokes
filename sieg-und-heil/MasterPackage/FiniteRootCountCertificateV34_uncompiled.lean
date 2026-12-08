import MasterPackage.FiniteRootCountLocalEquivalenceV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteRootCountCertificateV34

open ChallengerDefinitions
open FiniteLocalObstruction

/-!
# V34 finite root-count admissibility certificate — UNCOMPILED

The local missing-residue/root-count equivalence now lives in the separate
`FiniteRootCountLocalEquivalenceV34_uncompiled` micro-rib.  This historical
module retains only the global finite-check assembly and all established public
declaration names used by later certificate layers.

The module imports neither V32 nor V33.  It remains source-only until an exact
native audit is recorded.
-/

/-- Eligibility expressed entirely through finite coefficient and root-count data. -/
def FiniteRootCountEligibleCheck (S : FiniteAffineSystem) : Prop :=
  S.Nonempty ∧ S.PositiveSlopes ∧ PrimitiveForms S ∧
    SmallPrimeRootCountCheck S

/-- Primitive forms plus the finite root-count checks control every prime. -/
theorem all_prime_rootCount_lt_of_finite_check
    (S : FiniteAffineSystem)
    (hPrimitive : PrimitiveForms S)
    (hSmall : SmallPrimeRootCountCheck S)
    (p : ℕ) (hp : p.Prime) :
    S.localRootCount p < p := by
  by_cases hpcard : p ≤ S.forms.card
  · exact hSmall p hp hpcard
  · have hBound := localRootCount_le_card_of_primitive S hPrimitive p hp
    omega

/-- Global admissibility is an exact primitive-plus-finite-root-count condition. -/
theorem ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_ROOT_COUNTS
    (S : FiniteAffineSystem) :
    S.Admissible ↔ PrimitiveForms S ∧ SmallPrimeRootCountCheck S := by
  constructor
  · intro h
    have hFinite :=
      (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES S).1 h
    exact ⟨hFinite.1,
      (SMALL_PRIME_ADMISSIBILITY_IFF_ROOT_COUNT S).1 hFinite.2⟩
  · rintro ⟨hPrimitive, hSmall⟩
    apply (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES S).2
    exact ⟨hPrimitive,
      (SMALL_PRIME_ADMISSIBILITY_IFF_ROOT_COUNT S).2 hSmall⟩

/-- Eligibility has a finite root-count certificate. -/
theorem ELIGIBLE_IFF_FINITE_ROOT_COUNT_CHECK
    (S : FiniteAffineSystem) :
    S.Eligible ↔ FiniteRootCountEligibleCheck S := by
  constructor
  · rintro ⟨hNonempty, hSlopes, hAdm⟩
    obtain ⟨hPrimitive, hSmall⟩ :=
      (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_ROOT_COUNTS S).1 hAdm
    exact ⟨hNonempty, hSlopes, hPrimitive, hSmall⟩
  · rintro ⟨hNonempty, hSlopes, hPrimitive, hSmall⟩
    exact ⟨hNonempty, hSlopes,
      (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_ROOT_COUNTS S).2
        ⟨hPrimitive, hSmall⟩⟩

/-- The existential and root-count finite eligibility certificates coincide. -/
theorem FINITE_LOCAL_CHECK_IFF_FINITE_ROOT_COUNT_CHECK
    (S : FiniteAffineSystem) :
    FiniteEligibleCheck S ↔ FiniteRootCountEligibleCheck S :=
  (ELIGIBLE_IFF_FINITE_LOCAL_CHECK S).symm.trans
    (ELIGIBLE_IFF_FINITE_ROOT_COUNT_CHECK S)

#print axioms MasterPackage.FiniteRootCountCertificateV34.all_prime_rootCount_lt_of_finite_check
#print axioms MasterPackage.FiniteRootCountCertificateV34.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_ROOT_COUNTS
#print axioms MasterPackage.FiniteRootCountCertificateV34.ELIGIBLE_IFF_FINITE_ROOT_COUNT_CHECK
#print axioms MasterPackage.FiniteRootCountCertificateV34.FINITE_LOCAL_CHECK_IFF_FINITE_ROOT_COUNT_CHECK

end MasterPackage.FiniteRootCountCertificateV34
