import MasterPackage.FiniteLocalObstruction_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteRootCountCertificateV34

open ChallengerDefinitions
open FiniteLocalObstruction

/-!
# V34 finite root-count admissibility certificate — UNCOMPILED

For one finite affine system, the existence of an avoiding residue modulo `p`
is equivalent to the strict inequality

  localRootCount p < p.

Combining this with the primitive-coefficient root-count bound gives an exact
finite admissibility certificate: primitive coefficient pairs together with
`localRootCount p < p` only for primes `p ≤ number of forms`.

This file imports neither V32 nor V33.  It remains source-only until an exact
native audit is recorded.
-/

/-- The finite root-count checks needed below the automatic large-prime range. -/
def SmallPrimeRootCountCheck (S : FiniteAffineSystem) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ S.forms.card → S.localRootCount p < p

/-- Eligibility expressed entirely through finite coefficient and root-count data. -/
def FiniteRootCountEligibleCheck (S : FiniteAffineSystem) : Prop :=
  S.Nonempty ∧ S.PositiveSlopes ∧ PrimitiveForms S ∧
    SmallPrimeRootCountCheck S

/-- A residue survives exactly when the killed-residue count is not all of `p`. -/
theorem localRootCount_lt_iff_exists_avoiding_residue
    (S : FiniteAffineSystem) (p : ℕ) :
    S.localRootCount p < p ↔
      ∃ r : ℕ, r < p ∧ ∀ L ∈ S.forms, L.eval r % p ≠ 0 := by
  classical
  constructor
  · intro hlt
    by_contra hn
    have hkilled :
        ∀ r : ℕ, r < p → ∃ L ∈ S.forms, L.eval r % p = 0 := by
      intro r hr
      by_contra hnone
      apply hn
      refine ⟨r, hr, ?_⟩
      intro L hL hzero
      exact hnone ⟨L, hL, hzero⟩
    have hsub : Finset.range p ⊆
        (Finset.range p).filter
          (fun r => ∃ L ∈ S.forms, L.eval r % p = 0) := by
      intro r hr
      exact Finset.mem_filter.mpr
        ⟨hr, hkilled r (Finset.mem_range.mp hr)⟩
    have hcard : p ≤ S.localRootCount p := by
      unfold FiniteAffineSystem.localRootCount
      simpa only [Finset.card_range] using Finset.card_le_card hsub
    omega
  · rintro ⟨r, hr, hAvoid⟩
    let roots := (Finset.range p).filter
      (fun a => ∃ L ∈ S.forms, L.eval a % p = 0)
    have hrange : r ∈ Finset.range p := Finset.mem_range.mpr hr
    have hsub : roots ⊆ (Finset.range p).erase r := by
      intro a ha
      have hm := Finset.mem_filter.mp ha
      apply Finset.mem_erase.mpr
      refine ⟨?_, hm.1⟩
      intro he
      subst a
      obtain ⟨L, hL, hzero⟩ := hm.2
      exact hAvoid L hL hzero
    unfold FiniteAffineSystem.localRootCount
    change roots.card < p
    calc
      _ ≤ ((Finset.range p).erase r).card := Finset.card_le_card hsub
      _ < p := by
        simpa using Finset.card_erase_lt_of_mem hrange

/-- The two equivalent finite ways to state the small-prime local checks. -/
theorem SMALL_PRIME_ADMISSIBILITY_IFF_ROOT_COUNT
    (S : FiniteAffineSystem) :
    SmallPrimeAdmissibility S ↔ SmallPrimeRootCountCheck S := by
  constructor
  · intro h p hp hpcard
    exact (localRootCount_lt_iff_exists_avoiding_residue S p).2
      (h p hp hpcard)
  · intro h p hp hpcard
    exact (localRootCount_lt_iff_exists_avoiding_residue S p).1
      (h p hp hpcard)

/-- Primitive forms plus the finite root-count checks control every prime. -/
theorem all_prime_rootCount_lt_of_finite_check
    (S : FiniteAffineSystem)
    (hPrimitive : PrimitiveForms S)
    (hSmall : SmallPrimeRootCountCheck S)
    (p : ℕ) (hp : p.Prime) :
    S.localRootCount p < p := by
  by_cases hpcard : p ≤ S.forms.card
  · exact hSmall p hp hpcard
  · have hbound := localRootCount_le_card_of_primitive S hPrimitive p hp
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

#print axioms MasterPackage.FiniteRootCountCertificateV34.localRootCount_lt_iff_exists_avoiding_residue
#print axioms MasterPackage.FiniteRootCountCertificateV34.SMALL_PRIME_ADMISSIBILITY_IFF_ROOT_COUNT
#print axioms MasterPackage.FiniteRootCountCertificateV34.all_prime_rootCount_lt_of_finite_check
#print axioms MasterPackage.FiniteRootCountCertificateV34.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_ROOT_COUNTS
#print axioms MasterPackage.FiniteRootCountCertificateV34.ELIGIBLE_IFF_FINITE_ROOT_COUNT_CHECK
#print axioms MasterPackage.FiniteRootCountCertificateV34.FINITE_LOCAL_CHECK_IFF_FINITE_ROOT_COUNT_CHECK

end MasterPackage.FiniteRootCountCertificateV34
