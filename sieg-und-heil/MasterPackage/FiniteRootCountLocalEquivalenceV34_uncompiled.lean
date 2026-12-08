import MasterPackage.FiniteLocalObstruction_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteRootCountCertificateV34

open ChallengerDefinitions
open FiniteLocalObstruction

attribute [local instance] Classical.propDecidable

/-!
# V34 finite root-count local equivalence — UNCOMPILED

This micro-rib isolates the exact finite identity between a missing residue
modulo `p` and the strict root-count inequality `localRootCount p < p`.
It then transports only the bounded small-prime predicate.  The global
admissibility and eligibility assembly remains in the historical
`FiniteRootCountCertificateV34_uncompiled` facade.

The module imports neither V32 nor V33.  No native work-pass, certification,
database-admission, or theorem-binary-publication claim is attached.
-/

/-- The finite root-count checks needed below the automatic large-prime range. -/
def SmallPrimeRootCountCheck (S : FiniteAffineSystem) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ S.forms.card → S.localRootCount p < p

/-- A residue survives exactly when the killed-residue count is strictly below `p`. -/
theorem localRootCount_lt_iff_exists_avoiding_residue
    (S : FiniteAffineSystem) (p : ℕ) :
    S.localRootCount p < p ↔
      ∃ r : ℕ, r < p ∧ ∀ L ∈ S.forms, L.eval r % p ≠ 0 := by
  classical
  constructor
  · intro hlt
    by_contra hNoAvoiding
    have hKilled :
        ∀ r : ℕ, r < p → ∃ L ∈ S.forms, L.eval r % p = 0 := by
      intro r hr
      by_contra hNoWitness
      apply hNoAvoiding
      refine ⟨r, hr, ?_⟩
      intro L hL hZero
      exact hNoWitness ⟨L, hL, hZero⟩
    have hSubset : Finset.range p ⊆
        (Finset.range p).filter
          (fun r => ∃ L ∈ S.forms, L.eval r % p = 0) := by
      intro r hr
      exact Finset.mem_filter.mpr
        ⟨hr, hKilled r (Finset.mem_range.mp hr)⟩
    have hCard : p ≤ S.localRootCount p := by
      unfold FiniteAffineSystem.localRootCount
      simpa only [Finset.card_range] using Finset.card_le_card hSubset
    omega
  · rintro ⟨r, hr, hAvoid⟩
    let roots := (Finset.range p).filter
      (fun a => ∃ L ∈ S.forms, L.eval a % p = 0)
    have hrange : r ∈ Finset.range p := Finset.mem_range.mpr hr
    have hSubset : roots ⊆ (Finset.range p).erase r := by
      intro a ha
      have hm := Finset.mem_filter.mp ha
      apply Finset.mem_erase.mpr
      refine ⟨?_, hm.1⟩
      intro he
      subst a
      obtain ⟨L, hL, hZero⟩ := hm.2
      exact hAvoid L hL hZero
    unfold FiniteAffineSystem.localRootCount
    change roots.card < p
    calc
      _ ≤ ((Finset.range p).erase r).card := Finset.card_le_card hSubset
      _ < p := by
        simpa using Finset.card_erase_lt_of_mem hrange

/-- The avoiding-residue and root-count formulations of the finite checks coincide. -/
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

#print axioms MasterPackage.FiniteRootCountCertificateV34.localRootCount_lt_iff_exists_avoiding_residue
#print axioms MasterPackage.FiniteRootCountCertificateV34.SMALL_PRIME_ADMISSIBILITY_IFF_ROOT_COUNT

end MasterPackage.FiniteRootCountCertificateV34
