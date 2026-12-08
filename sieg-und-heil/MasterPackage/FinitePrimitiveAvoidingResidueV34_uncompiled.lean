import MasterPackage.FinitePrimitiveRootCountUpperV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteLocalObstruction

open ChallengerDefinitions

attribute [local instance] Classical.propDecidable

/-!
# V34 primitive avoiding-residue theorem — UNCOMPILED

This Stage 1D1B rib converts the primitive root-count upper bound into an
automatic avoiding residue whenever the prime exceeds the number of affine
forms.  It imports neither V32 nor V33 and carries no native work-pass,
certification, database-admission, or binary-publication claim.
-/

/-- Primitive forms cannot cover every residue once the prime exceeds their number. -/
theorem avoiding_residue_of_card_lt_prime
    (S : FiniteAffineSystem) (h : PrimitiveForms S)
    (p : ℕ) (hp : p.Prime) (hlarge : S.forms.card < p) :
    ∃ r : ℕ, r < p ∧ ∀ L ∈ S.forms, L.eval r % p ≠ 0 := by
  classical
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
  have hBound := localRootCount_le_card_of_primitive S h p hp
  omega

#print axioms MasterPackage.FiniteLocalObstruction.avoiding_residue_of_card_lt_prime

end MasterPackage.FiniteLocalObstruction
